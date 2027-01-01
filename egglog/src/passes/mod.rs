#![doc = include_str!("mod.md")]

pub(crate) mod congruence;
pub(crate) mod construct_into;
pub(crate) mod container_primitives;
pub(crate) mod extract_operands;
pub(crate) mod flatten;
pub(crate) mod globals;
pub(crate) mod input;
#[cfg(test)]
mod pass_snapshots;
pub(crate) mod proof_normal_form;
pub(crate) mod provenance;
pub(crate) mod table_primitives;

use crate::ast::desugar::desugar_command;
use crate::ast::{ResolvedAction, ResolvedMerge, ResolvedNCommand, ResolvedRule};
use crate::proofs::ground::fail;
use crate::proofs::proof_builder::ProofBuilder;
use crate::proofs::proof_checker::{evaluated_operands, live_commands};
use crate::proofs::proof_format::ProofId;
use crate::util::{HashMap, INTERNAL_SYMBOL_PREFIX, SymbolGen};
use crate::{EGraph, Error};
use congruence::{CongruencePass, CongruenceState, LoweredCommand};
use construct_into::construct_into_program;
use extract_operands::bind_operands;
use flatten::flatten_program;
use globals::{GlobalTables, remove_globals};
use input::lower_inputs;
use proof_normal_form::proof_form;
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
    pub(crate) fn of(graph: &EGraph) -> Self {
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

/// A pass's lowering of the next commands of a program, by the forms of
/// [`Program`] it takes and gives.
#[derive(Clone, Copy)]
enum Lower {
    Typed(TypedPass),
    /// Typed commands to typed commands, reading the files the commands
    /// name.
    Loading(fn(&EGraph, Vec<ResolvedNCommand>) -> Result<Vec<ResolvedNCommand>, Error>),
    /// Typed commands to commands the e-graph has yet to typecheck. The
    /// e-graph holds what the pass keeps from the commands before these.
    Encoding(fn(Vec<ResolvedNCommand>, &mut EGraph) -> Vec<LoweredCommand>),
    /// Untyped commands to untyped commands. The e-graph holds what the
    /// pass keeps from the commands before these.
    Untyped(fn(Vec<LoweredCommand>, &mut EGraph) -> Vec<LoweredCommand>),
}

/// A transformation of a program between typechecking and the commands the
/// e-graph runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Pass {
    /// Bind the operands of a query's primitives that the checker cannot
    /// evaluate: [`proof_normal_form`].
    ProofNormalForm,
    /// Replace each `(input …)` with an action per row of its file:
    /// [`input`].
    InputLowering,
    /// Evaluate the operands of each `extract` in top-level actions:
    /// [`extract_operands`].
    ExtractOperands,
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
pub(crate) const PASSES: [Pass; 8] = [
    Pass::ProofNormalForm,
    Pass::InputLowering,
    Pass::ExtractOperands,
    Pass::GlobalLowering,
    Pass::Flattening,
    Pass::ConstructInto,
    Pass::CongruenceLowering,
    Pass::ProvenanceRecording,
];

/// The first pass with a lift. A program as this pass takes it is a
/// *checking program*: the one proofs are about and are checked against.
pub(crate) const FIRST_LIFTED: Pass = Pass::ExtractOperands;

/// The passes with a lift, in the order they run.
fn lifted() -> &'static [Pass] {
    let first = PASSES.iter().position(|&pass| pass == FIRST_LIFTED);
    &PASSES[first.expect("PASSES lists every pass")..]
}

impl Pass {
    /// The pass's name in the files of the pass snapshot test.
    fn name(self) -> &'static str {
        match self {
            Self::ProofNormalForm => "proof_normal_form",
            Self::InputLowering => "input_lowering",
            Self::ExtractOperands => "extract_operands",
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
            Self::ProofNormalForm
            | Self::InputLowering
            | Self::ExtractOperands
            | Self::Flattening
            | Self::ConstructInto
            | Self::CongruenceLowering => Mode::TermEncoding,
            Self::ProvenanceRecording => Mode::Proofs,
        }
    }

    /// How the pass lowers the next commands of a program.
    fn lower(self) -> Lower {
        match self {
            Self::ProofNormalForm => Lower::Typed(|program, names, _| proof_form(program, names)),
            Self::InputLowering => Lower::Loading(lower_inputs),
            Self::ExtractOperands => {
                Lower::Typed(|program, names, _| bind_operands(program, names))
            }
            Self::GlobalLowering => Lower::Typed(remove_globals),
            Self::Flattening => Lower::Typed(|program, _, _| flatten_program(program)),
            Self::ConstructInto => Lower::Typed(|program, _, _| construct_into_program(program)),
            Self::CongruenceLowering => Lower::Encoding(lower_congruence),
            Self::ProvenanceRecording => Lower::Untyped(record),
        }
    }

    /// Run the pass over the next commands of the program `graph` runs.
    /// Panics if `program` is not in the form the pass takes, which only
    /// [`PASSES`] out of order gives it.
    fn run(self, program: Program, graph: &mut EGraph) -> Result<Program, Error> {
        Ok(match (self.lower(), program) {
            (Lower::Typed(lower), Program::Typed(commands)) => {
                Program::Typed(run_typed(lower, commands, graph))
            }
            (Lower::Loading(lower), Program::Typed(commands)) => {
                Program::Typed(lower(graph, commands)?)
            }
            (Lower::Encoding(lower), Program::Typed(commands)) => {
                Program::Untyped(lower(commands, graph))
            }
            (Lower::Untyped(lower), Program::Untyped(commands)) => {
                Program::Untyped(lower(commands, graph))
            }
            _ => panic!("{self:?} is out of order in the pass list"),
        })
    }

    /// Turn what proves rows in the program the pass gives into what proves
    /// them in the program it takes. Panics if `proved` is not in the form
    /// the pass's lift takes, which only [`PASSES`] out of order gives it,
    /// or if the pass has no lift.
    fn lift(self, proved: Proved, lifting: &mut Lifting) -> Result<Proved, Error> {
        Ok(match (self, proved) {
            (Self::ProvenanceRecording, Proved::Recorded(rows)) => {
                let (derivations, roots) = extract(&rows, lifting)?;
                Proved::Derived(derivations, roots)
            }
            (Self::CongruenceLowering, Proved::Derived(derivations, roots)) => {
                Proved::Proofs(lift_congruence(&derivations, &roots, lifting)?)
            }
            // The pass changes no conclusion.
            (Self::ConstructInto, proved @ Proved::Proofs(_)) => proved,
            (Self::Flattening, proved @ Proved::Proofs(_)) => {
                lift_steps(self, flatten::lift, lifting);
                proved
            }
            (Self::GlobalLowering, proved @ Proved::Proofs(_)) => {
                lift_steps(self, globals::lift, lifting);
                proved
            }
            // The checker counts the operands the pass binds among the
            // top-level actions of the program it takes, in the same order.
            (Self::ExtractOperands, proved @ Proved::Proofs(_)) => proved,
            _ => panic!("{self:?} has no lift for what proves these rows"),
        })
    }
}

/// Run the passes of `mode` over the next commands of the program `graph`
/// runs. Gives those commands as [`FIRST_LIFTED`] takes them, which are
/// the next commands of the checking program, and as the last pass gives
/// them. The first are empty in native mode, which proves nothing.
pub(crate) fn apply(
    mode: Mode,
    graph: &mut EGraph,
    program: Vec<ResolvedNCommand>,
) -> Result<(Vec<ResolvedNCommand>, Program), Error> {
    let mut checked = Vec::new();
    let mut program = Program::Typed(program);
    for pass in PASSES.iter().filter(|pass| pass.mode() <= mode) {
        if *pass == FIRST_LIFTED
            && mode != Mode::Native
            && let Program::Typed(commands) = &program
        {
            checked.clone_from(commands);
        }
        program = pass.run(program, graph)?;
    }
    Ok((checked, program))
}

/// What the passes make of the next commands of a program.
pub(crate) struct Lowering {
    /// The next commands of the checking program. Empty in native mode.
    pub(crate) checked: Vec<ResolvedNCommand>,
    /// The commands the e-graph executes.
    pub(crate) executed: Vec<ResolvedNCommand>,
}

/// Lower the next commands of the program `graph` runs to the commands it
/// executes: [`apply`] the passes of `mode`, then typecheck what they give
/// if the last of them gives untyped commands.
pub(crate) fn lower(
    mode: Mode,
    graph: &mut EGraph,
    program: Vec<ResolvedNCommand>,
) -> Result<Lowering, Error> {
    let (checked, program) = apply(mode, graph, program)?;
    let executed = match program {
        Program::Typed(commands) => commands,
        Program::Untyped(commands) => typecheck(commands, graph)?,
    };
    Ok(Lowering { checked, executed })
}

/// Typecheck commands the passes gave as the next commands `graph` executes.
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
        typed.extend(graph.typecheck_program(&desugared)?);
        graph.overall_report.typecheck += timer.elapsed();
    }
    Ok(typed)
}

/// Undo `passes` last to first, for what proves rows in the program the
/// last of them gives.
fn undo(passes: &[Pass], proved: Proved, lifting: &mut Lifting) -> Result<Proved, Error> {
    let mut passes = passes.iter().rev();
    passes.try_fold(proved, |proved, pass| pass.lift(proved, lifting))
}

/// Prove the rows with evidence `rows` in `graph`, which ran what the passes
/// gave of the checking program `lowered` describes. The proofs are about
/// that program.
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
    match undo(lifted(), Proved::Recorded(rows.to_vec()), &mut lifting)? {
        Proved::Proofs(proofs) => Ok(proofs),
        _ => unreachable!("undoing every pass with a lift gives proofs"),
    }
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

/// A checking program as each pass from [`FIRST_LIFTED`] up to congruence
/// lowering takes it.
///
/// No pass keeps what it gave, and a lowered program can be printed and run
/// again by an e-graph that never lowered it, so a lift runs the passes
/// again. A command is lowered when a rule, top-level action, or function it
/// holds is first asked for.
pub(crate) struct Lowered<'a> {
    /// The commands of the checking program that hold a rule, a function, or
    /// a top-level action.
    commands: Vec<&'a ResolvedNCommand>,
    /// The index in `commands` of each rule, by name.
    rules: HashMap<&'a str, usize>,
    /// The index in `commands` of each function, by name.
    functions: HashMap<&'a str, usize>,
    /// Each top-level action, in order: the index in `commands` of the
    /// command that runs it, and its index among the actions that command
    /// runs.
    actions: Vec<(usize, usize)>,
    names: RefCell<SymbolGen>,
    tables: RefCell<GlobalTables>,
    /// What each typed pass gives for each of `commands`, in the order of
    /// [`lifted`].
    given: Vec<Vec<OnceCell<Vec<ResolvedNCommand>>>>,
}

impl<'a> Lowered<'a> {
    /// `program` is a checking program. Rules and functions are those in
    /// effect at its end; a top-level action keeps its index among all of the
    /// program's actions.
    pub(crate) fn new(program: &'a [ResolvedNCommand]) -> Self {
        let mut commands = Vec::new();
        let mut rules = HashMap::default();
        let mut functions = HashMap::default();
        for command in live_commands(program) {
            let index = commands.len();
            match command {
                ResolvedNCommand::NormRule { rule } => {
                    rules.insert(rule.name.as_str(), index);
                }
                ResolvedNCommand::Function(function) => {
                    functions.insert(function.name.as_str(), index);
                }
                _ => continue,
            }
            commands.push(command);
        }
        let mut actions = Vec::new();
        for command in program {
            let runs = match command {
                ResolvedNCommand::CoreAction(_) => 1,
                // The operands an `extract` evaluates are top-level actions
                // too, as the checker counts them.
                ResolvedNCommand::Extract(_, expr, variants) => {
                    evaluated_operands(expr, variants).count()
                }
                _ => 0,
            };
            if runs > 0 {
                actions.extend((0..runs).map(|nth| (commands.len(), nth)));
                commands.push(command);
            }
        }
        let typed = lifted().iter();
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

    /// What the command at `index` of `commands` has become when `pass`
    /// takes it: after the passes of [`lifted`] before `pass`. Panics if
    /// `pass` has no lift or one of those is not a typed pass.
    fn lower_to(&self, pass: Pass, index: usize) -> &[ResolvedNCommand] {
        let position = lifted().iter().position(|&listed| listed == pass);
        let position = position.expect("no proof is about the program this pass takes");
        let Some(last) = position.checked_sub(1) else {
            return std::slice::from_ref(self.commands[index]);
        };
        let last_pass = lifted()[last];
        let Lower::Typed(lower) = last_pass.lower() else {
            panic!("no lift runs {} again", last_pass.name())
        };
        self.given[last][index].get_or_init(|| {
            let taken = self.lower_to(last_pass, index).to_vec();
            let names = &mut self.names.borrow_mut();
            let tables = &mut self.tables.borrow_mut();
            lower(taken, names, tables)
        })
    }

    /// The rule named `name` as `pass` takes it. [`FIRST_LIFTED`] takes it
    /// as the checking program has it.
    pub(crate) fn rule(&self, pass: Pass, name: &str) -> Option<&ResolvedRule> {
        let mut commands = self.lower_to(pass, *self.rules.get(name)?).iter();
        commands.find_map(|command| match command {
            ResolvedNCommand::NormRule { rule } => Some(rule),
            _ => None,
        })
    }

    /// The top-level action at `index` as `pass` takes it: the action, or
    /// from flattening on the flat actions that compute it. `index` counts
    /// the top-level actions of the checking program and the operands its
    /// `extract`s evaluate. [`FIRST_LIFTED`] takes such an operand inside
    /// its `extract`, so there is no action to give for it.
    pub(crate) fn action(&self, pass: Pass, index: usize) -> Option<&[ResolvedAction]> {
        let &(command, nth) = self.actions.get(index)?;
        let commands = self.lower_to(pass, command).iter();
        let mut actions = commands.filter_map(|command| match command {
            ResolvedNCommand::CoreAction(action) => Some(std::slice::from_ref(action)),
            ResolvedNCommand::CoreActions(actions) => Some(actions.0.as_slice()),
            _ => None,
        });
        actions.nth(nth)
    }

    /// The merge of `function` as `pass` takes it.
    pub(crate) fn merge(&self, pass: Pass, function: &str) -> Option<&ResolvedMerge> {
        let mut commands = self.lower_to(pass, *self.functions.get(function)?).iter();
        commands.find_map(|command| match command {
            ResolvedNCommand::Function(function) => function.merge.as_ref(),
            _ => None,
        })
    }
}

/// Congruence lowering. Top-level actions are numbered after those of the
/// commands lowered before these.
fn lower_congruence(program: Vec<ResolvedNCommand>, graph: &mut EGraph) -> Vec<LoweredCommand> {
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
    CongruencePass::lower(parser, types, state, program, next_action)
}

/// Provenance recording.
fn record(program: Vec<LoweredCommand>, graph: &mut EGraph) -> Vec<LoweredCommand> {
    let names = &mut graph.parser.symbol_gen;
    let sort = &graph.proof_state.proof_datatype;
    let state = graph
        .provenance_state
        .get_or_insert_with(|| ProvenanceState::new(sort.clone(), names));
    state.force_naive = graph.proof_state.force_proof_naive;
    let registry = graph
        .provenance_registry
        .get_or_insert_with(ProvenanceRegistry::default);
    let commands = registry.instrument(program, &mut graph.parser, state);
    commands.into_iter().map(LoweredCommand::from).collect()
}

/// Recording's lift: read the derivation of each of `rows` out of the
/// e-graph.
fn extract(
    rows: &[Evidence],
    lifting: &Lifting,
) -> Result<(Derivations, Vec<DerivationId>), Error> {
    let registry = lifting.registry()?;
    let (lists, writes) = (&registry.lists, &registry.writes);
    Derivations::extract(lifting.graph, lists, writes, &registry.missing, rows)
}

/// Congruence lowering's lift: a proof of each of `roots`, about the program
/// the pass took.
fn lift_congruence(
    derivations: &Derivations,
    roots: &[DerivationId],
    lifting: &mut Lifting,
) -> Result<Vec<ProofId>, Error> {
    let registry = lifting.registry()?;
    let lifted = congruence::lifting::lift(
        lifting.graph,
        lifting.lowered,
        &registry.lists,
        &registry.origins,
        derivations,
        lifting.proofs,
    )?;
    Ok(roots.iter().map(|id| lifted[id.0]).collect())
}

/// The lift of `pass`, which changes rule queries: rewrite every rule step
/// with `lift`, which is given the rule of a name as `pass` took it.
fn lift_steps(
    pass: Pass,
    lift: for<'r> fn(&dyn Fn(&str) -> &'r ResolvedRule, &mut ProofBuilder),
    lifting: &mut Lifting,
) {
    let lowered = lifting.lowered;
    let before = |name: &str| {
        let rule = lowered.rule(pass, name);
        rule.unwrap_or_else(|| panic!("lifting {pass:?}: a proof names no rule {name}"))
    };
    lift(&before, lifting.proofs);
}
