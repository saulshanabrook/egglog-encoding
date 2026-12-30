#![doc = include_str!("mod.md")]

pub(crate) mod congruence;
pub(crate) mod construct_into;
pub(crate) mod flatten;
pub(crate) mod globals;
mod lowered;
#[cfg(test)]
mod pass_snapshots;
pub(crate) mod provenance;

pub(crate) use lowered::Lowered;

use crate::EGraph;
use crate::ast::remove_globals::remove_globals;
use crate::ast::{ResolvedNCommand, ResolvedRule};
use crate::proofs::proof_builder::ProofBuilder;
use congruence::{CongruencePass, CongruenceState, LoweredCommand};
use construct_into::construct_into_program;
use flatten::flatten_program;
use provenance::ProvenanceState;
use provenance::registry::ProvenanceRegistry;
use std::fmt::{self, Display, Formatter};
use std::rc::Rc;

/// How an e-graph runs a program. A mode runs the passes of the modes before
/// it and its own.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Mode {
    /// The engine maintains equality.
    Native,
    /// The program maintains equality in tables of its own.
    TermEncoding,
    /// Term encoding, with every firing recorded.
    Proofs,
}

/// A program between two passes.
pub(crate) enum Program {
    /// Typed commands: what the passes up to congruence lowering take.
    Typed(Vec<ResolvedNCommand>),
    /// Commands the e-graph has yet to typecheck: what congruence lowering
    /// and the passes after it give.
    Untyped(Vec<LoweredCommand>),
}

impl Program {
    /// The typed commands. Panics if congruence lowering has run.
    pub(crate) fn typed(self) -> Vec<ResolvedNCommand> {
        match self {
            Self::Typed(commands) => commands,
            Self::Untyped(_) => panic!("congruence lowering has run on this program"),
        }
    }

    /// The untyped commands. Panics if congruence lowering has not run.
    pub(crate) fn untyped(self) -> Vec<LoweredCommand> {
        match self {
            Self::Untyped(commands) => commands,
            Self::Typed(_) => panic!("congruence lowering has not run on this program"),
        }
    }
}

impl Display for Program {
    /// One command per line.
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        let commands: Vec<String> = match self {
            Self::Typed(commands) => {
                let commands = commands.iter();
                commands
                    .map(|command| command.to_command().to_string())
                    .collect()
            }
            Self::Untyped(commands) => {
                let commands = commands.iter();
                commands.map(|item| item.command.to_string()).collect()
            }
        };
        write!(f, "{}", commands.join("\n"))
    }
}

/// How proofs about the program a pass gives become proofs about the program
/// it takes.
pub(crate) enum Lift {
    /// A proof about one is a proof about the other.
    Unchanged,
    /// Rewrite the rule steps of a proof store. The first argument gives the
    /// rule of a name in the program the pass takes.
    Steps(fn(&dyn Fn(&str) -> Rc<ResolvedRule>, &mut ProofBuilder)),
    /// [`ProvenanceRegistry::lift`] reads the proofs out of the e-graph that
    /// ran the program. It undoes recording and congruence lowering together.
    Reconstructed,
}

/// A transformation of a program, and how proofs come back through it.
pub(crate) struct Pass {
    pub(crate) name: &'static str,
    /// The first mode that runs the pass.
    pub(crate) mode: Mode,
    /// Run the pass over the next commands of the program the e-graph runs.
    /// The e-graph holds what the pass keeps from the commands before them.
    pub(crate) lower: fn(Program, &mut EGraph) -> Program,
    pub(crate) lift: Lift,
}

/// Every pass between a typechecked program and the commands the e-graph
/// runs, in order.
pub(crate) const PASSES: [Pass; 5] = [
    Pass {
        name: "global_lowering",
        mode: Mode::Native,
        lower: lower_globals,
        lift: Lift::Steps(globals::lift),
    },
    Pass {
        name: "flattening",
        mode: Mode::TermEncoding,
        lower: |program, _| Program::Typed(flatten_program(program.typed())),
        lift: Lift::Steps(flatten::lift),
    },
    Pass {
        name: "construct_into",
        mode: Mode::TermEncoding,
        lower: |program, _| Program::Typed(construct_into_program(program.typed())),
        lift: Lift::Unchanged,
    },
    Pass {
        name: "congruence_lowering",
        mode: Mode::TermEncoding,
        lower: lower_congruence,
        lift: Lift::Reconstructed,
    },
    Pass {
        name: "provenance_recording",
        mode: Mode::Proofs,
        lower: record,
        lift: Lift::Reconstructed,
    },
];

/// Run the passes of `mode` over the next commands of the program `graph`
/// runs.
pub(crate) fn lower(mode: Mode, graph: &mut EGraph, program: Vec<ResolvedNCommand>) -> Program {
    let passes = PASSES.iter().filter(|pass| pass.mode <= mode);
    passes.fold(Program::Typed(program), |program, pass| {
        (pass.lower)(program, graph)
    })
}

/// Global lowering. Under term encoding the tables of the globals belong to
/// the types of the program as written.
pub(crate) fn lower_globals(program: Program, graph: &mut EGraph) -> Program {
    let types = match graph.proof_state.original_typechecking.as_mut() {
        Some(source) => &mut source.type_info,
        None => &mut graph.type_info,
    };
    let names = &mut graph.parser.symbol_gen;
    let tables = &mut types.global_tables;
    Program::Typed(remove_globals(program.typed(), names, tables))
}

/// Congruence lowering. Top-level actions are numbered after those of the
/// commands before these.
fn lower_congruence(program: Program, graph: &mut EGraph) -> Program {
    let types = match graph.proof_state.original_typechecking.as_ref() {
        Some(source) => &source.type_info,
        None => &graph.type_info,
    };
    let names = &mut graph.parser.symbol_gen;
    let state = graph
        .congruence_state
        .get_or_insert_with(|| CongruenceState::new(names));
    let first_action = graph.proof_state.global_actions_numbered;
    let parser = &mut graph.parser;
    Program::Untyped(CongruencePass::lower(
        parser,
        types,
        state,
        program.typed(),
        first_action,
    ))
}

/// Provenance recording.
fn record(program: Program, graph: &mut EGraph) -> Program {
    let names = &mut graph.parser.symbol_gen;
    let sort = &graph.proof_state.proof_datatype;
    let state = graph
        .provenance_state
        .get_or_insert_with(|| ProvenanceState::new(sort.clone(), names));
    state.force_naive = graph.proof_state.force_proof_naive;
    let registry = graph
        .provenance_registry
        .get_or_insert_with(ProvenanceRegistry::default);
    let commands = registry.instrument(program.untyped(), &mut graph.parser, state);
    Program::Untyped(commands.into_iter().map(LoweredCommand::from).collect())
}
