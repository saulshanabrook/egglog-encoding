#![doc = include_str!("mod.md")]

pub(crate) mod congruence;
pub(crate) mod construct_into;
pub(crate) mod container_primitives;
pub(crate) mod flatten;
pub(crate) mod globals;
mod lowered;
#[cfg(test)]
mod pass_snapshots;
pub(crate) mod provenance;
pub(crate) mod table_primitives;

pub(crate) use lowered::Lowered;

use crate::ast::desugar::desugar_command;
use crate::ast::remove_globals::remove_globals;
use crate::ast::{ResolvedNCommand, ResolvedRule};
use crate::proofs::ground::fail;
use crate::proofs::proof_builder::ProofBuilder;
use crate::proofs::proof_format::ProofId;
use crate::{EGraph, Error};
use congruence::{CongruencePass, CongruenceState, LoweredCommand};
use construct_into::construct_into_program;
use flatten::flatten_program;
use provenance::ProvenanceState;
use provenance::extraction::{DerivationId, Derivations, Evidence};
use provenance::registry::ProvenanceRegistry;
use std::fmt::{self, Display, Formatter};
use std::rc::Rc;
use std::time::Instant;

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

impl Mode {
    /// How `graph` runs programs.
    fn of(graph: &EGraph) -> Self {
        if graph.proof_state.proofs_enabled {
            Self::Proofs
        } else if graph.proof_state.original_typechecking.is_some() {
            Self::TermEncoding
        } else {
            Self::Native
        }
    }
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

/// What proves the rows a lift was asked about, between two passes.
pub(crate) enum Proved {
    /// The firing that wrote each row and the index of that write, in the
    /// e-graph that ran the program: what recording gives.
    Recorded(Vec<Evidence>),
    /// A derivation of each row in the program recording took.
    Derived(Derivations, Vec<DerivationId>),
    /// A proof of each row, in the lift's proof builder. Its rule steps are
    /// about the program the last pass undone took.
    Proofs(Vec<ProofId>),
}

impl Proved {
    /// The recorded evidence. Panics if recording has been undone.
    fn recorded(self) -> Vec<Evidence> {
        match self {
            Self::Recorded(rows) => rows,
            _ => panic!("recording has been undone for these rows"),
        }
    }

    /// The derivations. Panics unless recording is the one pass undone.
    fn derived(self) -> (Derivations, Vec<DerivationId>) {
        match self {
            Self::Derived(derivations, roots) => (derivations, roots),
            _ => panic!("these rows are not at congruence lowering's output"),
        }
    }

    /// The proofs. Panics if congruence lowering has not been undone.
    fn proofs(self) -> Vec<ProofId> {
        match self {
            Self::Proofs(proofs) => proofs,
            _ => panic!("congruence lowering has not been undone for these rows"),
        }
    }
}

/// One lift of rows through the passes.
pub(crate) struct Lifting<'a> {
    /// Ran the program the passes gave.
    graph: &'a EGraph,
    /// The program the proofs are about, and what the passes make of it.
    lowered: &'a Lowered<'a>,
    proofs: &'a mut ProofBuilder,
    /// The index in [`PASSES`] of the pass being undone.
    pass: usize,
}

impl<'a> Lifting<'a> {
    /// What recording kept of the program `graph` ran.
    fn registry(&self) -> Result<&'a ProvenanceRegistry, Error> {
        let registry = self.graph.provenance_registry.as_ref();
        registry.ok_or_else(|| fail("no recorded provenance"))
    }

    /// Undo the pass at `index` of [`PASSES`]. The passes after it are
    /// already undone.
    fn undo(&mut self, index: usize, proved: Proved) -> Result<Proved, Error> {
        self.pass = index;
        (PASSES[index].lift)(proved, self)
    }
}

/// A transformation of a program, and how proofs come back through it.
pub(crate) struct Pass {
    pub(crate) name: &'static str,
    /// The first mode that runs the pass.
    pub(crate) mode: Mode,
    /// Run the pass over the next commands of the program the e-graph runs.
    /// The e-graph holds what the pass keeps from the commands before them.
    pub(crate) lower: fn(Program, &mut EGraph) -> Program,
    /// Turn what proves rows in the program the pass gives into what proves
    /// them in the program it takes.
    pub(crate) lift: fn(Proved, &mut Lifting) -> Result<Proved, Error>,
}

/// Every pass between a typechecked program and the commands the e-graph
/// runs, in order.
pub(crate) const PASSES: [Pass; 5] = [
    Pass {
        name: "global_lowering",
        mode: Mode::Native,
        lower: lower_globals,
        lift: |proved, lifting| lift_steps(globals::lift, proved, lifting),
    },
    Pass {
        name: "flattening",
        mode: Mode::TermEncoding,
        lower: |program, _| Program::Typed(flatten_program(program.typed())),
        lift: |proved, lifting| lift_steps(flatten::lift, proved, lifting),
    },
    Pass {
        name: "construct_into",
        mode: Mode::TermEncoding,
        lower: |program, _| Program::Typed(construct_into_program(program.typed())),
        // The pass changes no conclusion.
        lift: |proved, _| Ok(proved),
    },
    Pass {
        name: "congruence_lowering",
        mode: Mode::TermEncoding,
        lower: lower_congruence,
        lift: lift_congruence,
    },
    Pass {
        name: "provenance_recording",
        mode: Mode::Proofs,
        lower: record,
        lift: extract,
    },
];

/// Run the passes of `mode` over the next commands of the program `graph`
/// runs.
pub(crate) fn apply(mode: Mode, graph: &mut EGraph, program: Vec<ResolvedNCommand>) -> Program {
    let passes = PASSES.iter().filter(|pass| pass.mode <= mode);
    passes.fold(Program::Typed(program), |program, pass| {
        (pass.lower)(program, graph)
    })
}

/// Lower the next commands of the program `graph` runs to the commands it
/// executes: run the passes of its mode, then typecheck what they give if
/// the last of them gives untyped commands.
pub(crate) fn lower(
    graph: &mut EGraph,
    program: Vec<ResolvedNCommand>,
) -> Result<Vec<ResolvedNCommand>, Error> {
    match apply(Mode::of(graph), graph, program) {
        Program::Typed(commands) => Ok(commands),
        Program::Untyped(commands) => typecheck(commands, graph),
    }
}

/// Typecheck commands the passes gave as the next commands `graph` executes.
/// The globals those commands bind become rows, as the source's did.
fn typecheck(
    commands: Vec<LoweredCommand>,
    graph: &mut EGraph,
) -> Result<Vec<ResolvedNCommand>, Error> {
    let mut typed = Vec::new();
    for item in commands {
        let testing = graph.proof_state.proof_testing;
        let desugared = desugar_command(item.command, &mut graph.parser, testing)?;
        for command in &desugared {
            log::trace!("Desugared term encoding: {}", command.to_command());
        }
        let timer = Instant::now();
        let commands = graph.typecheck_program(&desugared)?;
        graph.overall_report.typecheck += timer.elapsed();
        let names = &mut graph.parser.symbol_gen;
        let tables = &mut graph.type_info.global_tables;
        typed.extend(remove_globals(commands, names, tables));
    }
    Ok(typed)
}

/// Prove the rows with evidence `rows` in `graph`, which ran what the passes
/// gave of the checking program `lowered` describes. The proofs are about
/// that program as written.
pub(crate) fn lift(
    graph: &EGraph,
    lowered: &Lowered,
    rows: &[Evidence],
    proofs: &mut ProofBuilder,
) -> Result<Vec<ProofId>, Error> {
    let mut lifting = Lifting {
        graph,
        lowered,
        proofs,
        pass: PASSES.len(),
    };
    let mut proved = Proved::Recorded(rows.to_vec());
    for index in (0..PASSES.len()).rev() {
        proved = lifting.undo(index, proved)?;
    }
    Ok(proved.proofs())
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
/// commands lowered before these.
fn lower_congruence(program: Program, graph: &mut EGraph) -> Program {
    let types = match graph.proof_state.original_typechecking.as_ref() {
        Some(source) => &source.type_info,
        None => &graph.type_info,
    };
    let names = &mut graph.parser.symbol_gen;
    let state = graph
        .congruence_state
        .get_or_insert_with(|| CongruenceState::new(names));
    let next_action = &mut graph.proof_state.global_actions_numbered;
    let parser = &mut graph.parser;
    Program::Untyped(CongruencePass::lower(
        parser,
        types,
        state,
        program.typed(),
        next_action,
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

/// Recording's lift: read the derivation of each row out of the e-graph.
fn extract(proved: Proved, lifting: &mut Lifting) -> Result<Proved, Error> {
    let registry = lifting.registry()?;
    let (lists, writes) = (&registry.lists, &registry.writes);
    let rows = proved.recorded();
    let (derivations, roots) =
        Derivations::extract(lifting.graph, lists, writes, &registry.missing, &rows)?;
    Ok(Proved::Derived(derivations, roots))
}

/// Congruence lowering's lift: turn each derivation into a proof about the
/// program the pass took.
fn lift_congruence(proved: Proved, lifting: &mut Lifting) -> Result<Proved, Error> {
    let registry = lifting.registry()?;
    let (derivations, roots) = proved.derived();
    let lifted = congruence::lifting::lift(
        lifting.graph,
        lifting.lowered,
        &registry.lists,
        &registry.origins,
        &derivations,
        lifting.proofs,
    )?;
    Ok(Proved::Proofs(
        roots.iter().map(|id| lifted[id.0]).collect(),
    ))
}

/// The lift of a pass that changes rule queries: rewrite every rule step
/// with `lift`, which is given the rule of a name in the program the pass
/// took.
fn lift_steps(
    lift: fn(&dyn Fn(&str) -> Rc<ResolvedRule>, &mut ProofBuilder),
    proved: Proved,
    lifting: &mut Lifting,
) -> Result<Proved, Error> {
    let (lowered, pass) = (lifting.lowered, lifting.pass);
    lift(&|name| lowered.rule_before(pass, name), lifting.proofs);
    Ok(proved)
}
