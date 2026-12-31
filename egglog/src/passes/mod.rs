#![doc = include_str!("mod.md")]

pub(crate) mod congruence;
pub(crate) mod construct_into;
pub(crate) mod container_primitives;
pub(crate) mod flatten;
pub(crate) mod globals;
#[cfg(test)]
mod pass_snapshots;
pub(crate) mod provenance;
pub(crate) mod table_primitives;

use crate::ast::desugar::desugar_command;
use crate::ast::{ResolvedAction, ResolvedMerge, ResolvedNCommand, ResolvedRule};
use crate::proofs::ground::fail;
use crate::proofs::proof_builder::ProofBuilder;
use crate::proofs::proof_format::ProofId;
use crate::util::{HashMap, INTERNAL_SYMBOL_PREFIX, SymbolGen};
use crate::{EGraph, Error};
use congruence::{CongruencePass, CongruenceState, LoweredCommand};
use construct_into::construct_into_program;
use flatten::flatten_program;
use globals::{GlobalTables, remove_globals};
use provenance::ProvenanceState;
use provenance::extraction::{DerivationId, Derivations, Evidence};
use provenance::registry::ProvenanceRegistry;
use std::cell::{OnceCell, RefCell};
use std::fmt::{self, Display, Formatter};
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
    /// The program the proofs are about, as each pass takes it.
    lowered: &'a Lowered<'a>,
    proofs: &'a mut ProofBuilder,
}

impl<'a> Lifting<'a> {
    /// What recording kept of the program `graph` ran.
    fn registry(&self) -> Result<&'a ProvenanceRegistry, Error> {
        let registry = self.graph.provenance_registry.as_ref();
        registry.ok_or_else(|| fail("no recorded provenance"))
    }
}

/// A pass from typed commands to typed commands, given a supply of names and
/// the tables of the program's globals. It keeps nothing else, so a lift can
/// run it again on the program it is given: see [`Lowered`].
type TypedPass =
    fn(Vec<ResolvedNCommand>, &mut SymbolGen, &mut GlobalTables) -> Vec<ResolvedNCommand>;

/// A pass's lowering of the next commands of a program.
#[derive(Clone, Copy)]
enum Lower {
    Typed(TypedPass),
    /// To commands the e-graph has yet to typecheck. The e-graph holds what
    /// the pass keeps from the commands before these.
    Untyped(fn(Program, &mut EGraph) -> Program),
}

/// A transformation of a program between typechecking and the commands the
/// e-graph runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Pass {
    /// Store globals in tables: [`globals`].
    GlobalLowering,
    /// Bind nested calls to variables: [`flatten`].
    Flattening,
    /// Build a `union`'s constructor operand in the e-class of its other
    /// operand: [`mod@construct_into`].
    ConstructInto,
    /// Replace built-in equality with tables and the rules that maintain
    /// them: [`congruence`].
    CongruenceLowering,
    /// Record each firing: [`provenance`].
    ProvenanceRecording,
}

/// Every pass, in the order they run.
pub(crate) const PASSES: [Pass; 5] = [
    Pass::GlobalLowering,
    Pass::Flattening,
    Pass::ConstructInto,
    Pass::CongruenceLowering,
    Pass::ProvenanceRecording,
];

impl Pass {
    /// The pass's name in the files of the pass snapshot test.
    fn name(self) -> &'static str {
        match self {
            Self::GlobalLowering => "global_lowering",
            Self::Flattening => "flattening",
            Self::ConstructInto => "construct_into",
            Self::CongruenceLowering => "congruence_lowering",
            Self::ProvenanceRecording => "provenance_recording",
        }
    }

    /// The first mode that runs the pass.
    fn mode(self) -> Mode {
        match self {
            Self::GlobalLowering => Mode::Native,
            Self::Flattening | Self::ConstructInto | Self::CongruenceLowering => Mode::TermEncoding,
            Self::ProvenanceRecording => Mode::Proofs,
        }
    }

    /// How the pass lowers the next commands of a program.
    fn lower(self) -> Lower {
        match self {
            Self::GlobalLowering => Lower::Typed(remove_globals),
            Self::Flattening => Lower::Typed(|program, _, _| flatten_program(program)),
            Self::ConstructInto => Lower::Typed(|program, _, _| construct_into_program(program)),
            Self::CongruenceLowering => Lower::Untyped(lower_congruence),
            Self::ProvenanceRecording => Lower::Untyped(record),
        }
    }

    /// Run the pass over the next commands of the program `graph` runs.
    fn run(self, program: Program, graph: &mut EGraph) -> Program {
        match self.lower() {
            Lower::Typed(lower) => Program::Typed(run_typed(lower, program.typed(), graph)),
            Lower::Untyped(lower) => lower(program, graph),
        }
    }

    /// Turn what proves rows in the program the pass gives into what proves
    /// them in the program it takes.
    fn lift(self, proved: Proved, lifting: &mut Lifting) -> Result<Proved, Error> {
        match self {
            Self::GlobalLowering => lift_steps(self, globals::lift, proved, lifting),
            Self::Flattening => lift_steps(self, flatten::lift, proved, lifting),
            // The pass changes no conclusion.
            Self::ConstructInto => Ok(proved),
            Self::CongruenceLowering => lift_congruence(proved, lifting),
            Self::ProvenanceRecording => extract(proved, lifting),
        }
    }
}

/// Run the passes of `mode` over the next commands of the program `graph`
/// runs.
pub(crate) fn apply(mode: Mode, graph: &mut EGraph, program: Vec<ResolvedNCommand>) -> Program {
    let passes = PASSES.iter().filter(|pass| pass.mode() <= mode);
    passes.fold(Program::Typed(program), |program, pass| {
        pass.run(program, graph)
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
    };
    let mut proved = Proved::Recorded(rows.to_vec());
    for pass in PASSES.iter().rev() {
        proved = pass.lift(proved, &mut lifting)?;
    }
    Ok(proved.proofs())
}

/// Run a typed pass over the next commands of the program `graph` runs.
/// Under term encoding the tables of the globals belong to the types of the
/// program as written.
fn run_typed(
    pass: TypedPass,
    commands: Vec<ResolvedNCommand>,
    graph: &mut EGraph,
) -> Vec<ResolvedNCommand> {
    let types = match graph.proof_state.original_typechecking.as_mut() {
        Some(source) => &mut source.type_info,
        None => &mut graph.type_info,
    };
    let names = &mut graph.parser.symbol_gen;
    pass(commands, names, &mut types.global_tables)
}

/// The checking program as each pass up to congruence lowering takes it. The
/// checking program is the one proofs are checked against: the user's
/// program, typechecked and in
/// [proof normal form](crate::proofs::proof_normal_form), before any pass.
///
/// No pass keeps what it gave, and a lowered program can be printed and run
/// again by an e-graph that never lowered it, so a lift runs the passes
/// again. A rule, top-level action, or function is lowered when first asked
/// for.
pub(crate) struct Lowered<'a> {
    /// The rules, top-level actions, and functions of the checking program.
    commands: Vec<&'a ResolvedNCommand>,
    /// The index in `commands` of each rule, by name.
    rules: HashMap<&'a str, usize>,
    /// The index in `commands` of each function, by name.
    functions: HashMap<&'a str, usize>,
    /// The index in `commands` of each top-level action, in order.
    actions: Vec<usize>,
    names: RefCell<SymbolGen>,
    tables: RefCell<GlobalTables>,
    /// What each typed pass gives for each of `commands`, in the order of
    /// [`PASSES`].
    given: Vec<Vec<OnceCell<Box<ResolvedNCommand>>>>,
}

impl<'a> Lowered<'a> {
    /// `program` is a checking program.
    pub(crate) fn new(program: &'a [ResolvedNCommand]) -> Self {
        let mut commands = Vec::new();
        let mut rules = HashMap::default();
        let mut functions = HashMap::default();
        let mut actions = Vec::new();
        for command in program {
            let index = commands.len();
            match command {
                ResolvedNCommand::NormRule { rule } => {
                    rules.entry(rule.name.as_str()).or_insert(index);
                }
                ResolvedNCommand::Function(function) => {
                    functions.insert(function.name.as_str(), index);
                }
                ResolvedNCommand::CoreAction(_) => actions.push(index),
                _ => continue,
            }
            commands.push(command);
        }
        let typed = PASSES.iter();
        let typed = typed.take_while(|pass| matches!(pass.lower(), Lower::Typed(_)));
        let given = typed.map(|_| commands.iter().map(|_| OnceCell::new()).collect());
        // A lift is given the checking program alone, not the tables the
        // program that ran stored its globals in. So the tables are named
        // afresh, which no lift notices: lifting drops every read of a
        // global's table from a proof.
        let mut names = SymbolGen::new(INTERNAL_SYMBOL_PREFIX.to_owned());
        let tables = GlobalTables::for_program(program, &mut names);
        Self {
            given: given.collect(),
            commands,
            rules,
            functions,
            actions,
            names: RefCell::new(names),
            tables: RefCell::new(tables),
        }
    }

    /// The command at `index` of `commands` as `pass` takes it: after the
    /// passes before `pass`. Panics if one of those is not a typed pass.
    fn lower_to(&self, pass: Pass, index: usize) -> &ResolvedNCommand {
        let position = PASSES.iter().position(|&listed| listed == pass);
        let position = position.expect("every pass is listed");
        let Some(last) = position.checked_sub(1) else {
            return self.commands[index];
        };
        let last_pass = PASSES[last];
        let Lower::Typed(lower) = last_pass.lower() else {
            panic!("no lift runs {} again", last_pass.name())
        };
        self.given[last][index].get_or_init(|| {
            let taken = self.lower_to(last_pass, index).clone();
            let names = &mut self.names.borrow_mut();
            let tables = &mut self.tables.borrow_mut();
            // Every global already has its table, so the pass declares none.
            let mut given = lower(vec![taken], names, tables);
            let command = given.pop().expect("a pass gives a command for each");
            assert!(given.is_empty(), "a pass gives one command for each");
            Box::new(command)
        })
    }

    /// The rule named `name` as `pass` takes it. Global lowering, the first
    /// pass, takes it as written.
    pub(crate) fn rule(&self, pass: Pass, name: &str) -> Option<&ResolvedRule> {
        match self.lower_to(pass, *self.rules.get(name)?) {
            ResolvedNCommand::NormRule { rule } => Some(rule),
            _ => unreachable!("a pass gives a rule for a rule"),
        }
    }

    /// The top-level action at `index`, counting top-level actions alone, as
    /// `pass` takes it: the action, or from flattening on the flat actions
    /// that compute it.
    pub(crate) fn action(&self, pass: Pass, index: usize) -> Option<&[ResolvedAction]> {
        match self.lower_to(pass, *self.actions.get(index)?) {
            ResolvedNCommand::CoreAction(action) => Some(std::slice::from_ref(action)),
            ResolvedNCommand::CoreActions(actions) => Some(&actions.0),
            _ => unreachable!("a pass gives actions for an action"),
        }
    }

    /// The merge of `function` as `pass` takes it.
    pub(crate) fn merge(&self, pass: Pass, function: &str) -> Option<&ResolvedMerge> {
        match self.lower_to(pass, *self.functions.get(function)?) {
            ResolvedNCommand::Function(function) => function.merge.as_ref(),
            _ => unreachable!("a pass gives a function for a function"),
        }
    }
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

/// The lift of `pass`, which changes rule queries: rewrite every rule step
/// with `lift`, which is given the rule of a name as `pass` took it.
fn lift_steps(
    pass: Pass,
    lift: for<'r> fn(&dyn Fn(&str) -> &'r ResolvedRule, &mut ProofBuilder),
    proved: Proved,
    lifting: &mut Lifting,
) -> Result<Proved, Error> {
    let lowered = lifting.lowered;
    let before = |name: &str| {
        let rule = lowered.rule(pass, name);
        rule.unwrap_or_else(|| panic!("lifting {pass:?}: a proof names no rule {name}"))
    };
    lift(&before, lifting.proofs);
    Ok(proved)
}
