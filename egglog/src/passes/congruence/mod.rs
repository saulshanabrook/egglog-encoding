#![doc = include_str!("mod.md")]

pub(crate) mod lifting;
mod maintain;

use crate::ArcSort;
use crate::ast::{
    Change, Command, ContainerPrimitives, FunctionSubtype, GenericRunConfig, GenericSchedule,
    Literal, Parser, ResolvedAction, ResolvedExpr, ResolvedExprExt, ResolvedFact, ResolvedNCommand,
    ResolvedRule, ResolvedSchedule, RunConfig, Schedule,
};
use crate::core::ResolvedCall;
use crate::passes::construct_into::is_constructor;
use crate::passes::flatten::flat::{FlatAction, FlatFact, call, reads_table};
use crate::passes::flatten::flat_value;
use crate::span;
use crate::typechecking::TypeInfo;
use crate::util::{FreshGen, HashMap, SymbolGen};
use std::iter::once;

/// What a firing of a generated command's actions means for the program this
/// pass lowered. Rules, functions, and actions are named as that program
/// names them.
#[derive(Clone)]
pub(crate) enum Origin {
    /// The rule with this name fired.
    Rule(String),
    /// The top-level action at this index among the program's actions ran.
    Action(usize),
    /// One term was given two parents.
    ParentCollision,
    /// One term was put in two e-classes.
    ViewCollision,
    /// This function's merge expression ran.
    Merge(String),
    /// A term's parent was replaced by that parent's parent.
    Compress,
    /// A row of `function` was rewritten over the representatives of
    /// `columns`.
    Rebuild {
        function: String,
        columns: Vec<usize>,
    },
}

pub(crate) struct LoweredCommand {
    pub command: Command,
    /// `None` when firing the command proves no equality.
    pub origin: Option<Origin>,
}

impl From<Command> for LoweredCommand {
    /// A command whose firings prove no equality.
    fn from(command: Command) -> Self {
        Self {
            command,
            origin: None,
        }
    }
}

#[derive(Clone)]
pub(crate) struct CongruenceState {
    parents: HashMap<String, String>,
    /// The primitive returning a term's leader, by sort.
    canonicalizers: HashMap<String, String>,
    /// The interning primitive of each constructor's view.
    interners: HashMap<String, String>,
    /// The primitive reading each function view's value.
    roots: HashMap<String, String>,
    containers: HashMap<String, String>,
    markers: HashMap<String, String>,
    compression: String,
    rebuilding: String,
    cleanup: String,
    subsumption: String,
    declared: bool,
}

struct View {
    columns: Vec<ArcSort>,
    eclass: bool,
    indexes: Vec<(String, String)>,
}

impl CongruenceState {
    pub(crate) fn is_maintenance(&self, ruleset: &str) -> bool {
        [
            &self.compression,
            &self.rebuilding,
            &self.cleanup,
            &self.subsumption,
        ]
        .iter()
        .any(|name| name.as_str() == ruleset)
    }

    pub(crate) fn new(names: &mut SymbolGen) -> Self {
        Self {
            parents: HashMap::default(),
            canonicalizers: HashMap::default(),
            interners: HashMap::default(),
            roots: HashMap::default(),
            containers: HashMap::default(),
            markers: HashMap::default(),
            compression: names.fresh("parent"),
            rebuilding: names.fresh("rebuilding"),
            cleanup: names.fresh("rebuilding_cleanup"),
            subsumption: names.fresh("subsume_ruleset"),
            declared: false,
        }
    }

    /// The schedule that rebuilds the tables. The tables are rebuilt when it
    /// has nothing left to do: every row holds leaders, and every row marked
    /// for subsumption is subsumed.
    pub(crate) fn maintenance<Head, Leaf>(&self) -> GenericSchedule<Head, Leaf> {
        let run = |ruleset: &String| {
            let ruleset = ruleset.clone();
            GenericSchedule::Run(
                span!(),
                GenericRunConfig {
                    ruleset,
                    until: None,
                },
            )
        };
        let saturate = |schedule| GenericSchedule::Saturate(span!(), Box::new(schedule));
        let rebuild = vec![
            run(&self.cleanup),
            saturate(run(&self.compression)),
            run(&self.rebuilding),
        ];
        let rebuild = saturate(GenericSchedule::Sequence(span!(), rebuild));
        GenericSchedule::Sequence(span!(), vec![rebuild, run(&self.subsumption)])
    }
}

pub(crate) struct CongruencePass<'a> {
    parser: &'a mut Parser,
    syntax_parser: Parser,
    types: &'a TypeInfo,
    state: &'a mut CongruenceState,
    pending: Vec<LoweredCommand>,
}

impl<'a> CongruencePass<'a> {
    pub(crate) fn lower(
        parser: &'a mut Parser,
        types: &'a TypeInfo,
        state: &'a mut CongruenceState,
        commands: Vec<ResolvedNCommand>,
        first_action: usize,
    ) -> Vec<LoweredCommand> {
        let mut pass = Self {
            parser,
            syntax_parser: Parser::default(),
            types,
            state,
            pending: Vec::new(),
        };
        pass.syntax_parser.ensure_no_reserved_symbols = false;
        let mut out = Vec::new();
        if !pass.state.declared {
            let header = format!(
                "(ruleset {}) (ruleset {}) (ruleset {}) (ruleset {})",
                pass.state.compression,
                pass.state.rebuilding,
                pass.state.cleanup,
                pass.state.subsumption
            );
            out.extend(pass.emit(&header, None));
            pass.state.declared = true;
        }
        let mut next_action = first_action;
        for command in commands {
            let lowered = pass.command(&command, next_action);
            out.append(&mut pass.pending);
            out.extend(lowered);
            if matches!(command, ResolvedNCommand::CoreActions(_)) {
                next_action += 1;
            }
        }
        out
    }

    fn fresh(&mut self) -> String {
        self.parser.symbol_gen.fresh("cv")
    }

    fn parse(&mut self, input: &str) -> Vec<Command> {
        let commands = self.syntax_parser.get_program_from_string(None, input);
        commands
            .expect("generated congruence program must parse")
            .into_iter()
            .map(|command| {
                if matches!(command, Command::Rule { .. }) {
                    let mut variables = HashMap::default();
                    command.map_symbols(&mut |name| name, &mut |name| {
                        variables
                            .entry(name)
                            .or_insert_with(|| self.parser.symbol_gen.fresh("local"))
                            .clone()
                    })
                } else {
                    command
                }
            })
            .collect()
    }

    /// Parse generated `code`. A firing of any command in it means `origin`.
    fn emit(&mut self, code: &str, origin: Option<Origin>) -> Vec<LoweredCommand> {
        let commands = self.parse(code).into_iter();
        commands
            .map(|command| LoweredCommand {
                command,
                origin: origin.clone(),
            })
            .collect()
    }

    fn sort(&self, name: &str) -> ArcSort {
        self.types
            .get_sort_by_name(name)
            .expect("source sort is resolved")
            .clone()
    }

    fn parent(&mut self, sort: &str) -> String {
        if let Some(name) = self.state.parents.get(sort) {
            return name.clone();
        }
        let name = self.parser.symbol_gen.fresh(&format!("UF_{sort}"));
        self.state.parents.insert(sort.to_owned(), name.clone());
        name
    }

    fn canonicalizer(&mut self, sort: &str) -> String {
        if let Some(name) = self.state.canonicalizers.get(sort) {
            return name.clone();
        }
        let name = self.parser.symbol_gen.fresh(&format!("canon_{sort}"));
        self.state
            .canonicalizers
            .insert(sort.to_owned(), name.clone());
        name
    }

    /// Lower the flat facts `source`, in order.
    fn query(&mut self, source: &[ResolvedFact]) -> Vec<String> {
        let mut facts = Vec::new();
        for fact in source {
            match FlatFact::new(fact, reads_table) {
                FlatFact::Read { head, args, output } => {
                    let call = format!("({head} {})", operands(args));
                    facts.push(match output {
                        Some(output) => format!("(= {output} {call})"),
                        None => call,
                    });
                }
                // A variable or literal alone matches no row.
                FlatFact::Computation => {
                    if !matches!(
                        fact,
                        ResolvedFact::Fact(ResolvedExpr::Var(..) | ResolvedExpr::Lit(..))
                    ) {
                        facts.push(fact.to_string());
                    }
                }
            }
        }
        facts
    }

    /// Lower `expr`: a variable, a literal, or a call applied to variables
    /// and literals.
    fn expr(&self, expr: &ResolvedExpr) -> String {
        let Some((head, args)) = call(expr) else {
            return expr.to_string();
        };
        let name = match head {
            ResolvedCall::Func(function) if is_constructor(head) => {
                self.state.interners[&function.name].as_str()
            }
            _ => head.name(),
        };
        format!("({name} {})", operands(args))
    }

    /// Lower the flat actions `source`, in order.
    fn actions(&mut self, source: &[ResolvedAction]) -> Vec<String> {
        let mut out = Vec::new();
        for action in source {
            match FlatAction::new(action) {
                FlatAction::Call { var, call, .. } => {
                    // A call standing as an action binds a variable nothing
                    // reads.
                    let var = var.map_or_else(|| self.fresh(), |var| var.name.clone());
                    out.push(format!("(let {var} {})", self.expr(call)));
                }
                FlatAction::Alias { var, value } => {
                    out.push(format!("(let {} {value})", var.name));
                }
                FlatAction::Value(_) => {}
                FlatAction::Set { head, args, value } => {
                    out.push(format!("(set ({head} {}) {value})", operands(args)));
                }
                FlatAction::Union(lhs, rhs) => {
                    let parent = self.parent(lhs.output_type().name());
                    out.push(format!(
                        "(set ({parent} (ordering-max {lhs} {rhs})) (ordering-min {lhs} {rhs}))"
                    ));
                }
                // Building the term with `target` as its e-class unions the
                // two.
                FlatAction::Into {
                    head, args, target, ..
                } => out.push(format!("(set ({head} {}) {target})", operands(args))),
                FlatAction::Change {
                    change: Change::Delete,
                    head,
                    args,
                } => out.push(format!("(delete ({head} {}))", operands(args))),
                FlatAction::Change {
                    change: Change::Subsume,
                    head,
                    args,
                } => {
                    let ResolvedCall::Func(func) = head else {
                        unreachable!("resolved change names a function")
                    };
                    let marker = self.subsume_marker(func);
                    out.push(format!("(set ({marker} {}) ())", operands(args)));
                }
                FlatAction::Panic => out.push(action.to_string()),
            }
        }
        out
    }

    /// Lower the flat actions `source` and the expression `value` they
    /// compute, to actions and the variable or literal holding the value.
    fn value(&mut self, source: &[ResolvedAction], value: &ResolvedExpr) -> (Vec<String>, String) {
        let mut actions = self.actions(source);
        let lowered = self.expr(value);
        if !matches!(value, ResolvedExpr::Call(..)) {
            return (actions, lowered);
        }
        let var = self.fresh();
        actions.push(format!("(let {var} {lowered})"));
        (actions, var)
    }

    /// Lower `expr`, which is not flat, to the actions computing it and the
    /// variable or literal holding its value. An `extract` holds such
    /// expressions, where the commands flattening reaches hold actions.
    fn nested_value(&mut self, expr: &ResolvedExpr) -> (Vec<String>, String) {
        let mut flat = flat_value(expr, &mut self.parser.symbol_gen).0;
        let Some(ResolvedAction::Expr(_, value)) = flat.pop() else {
            unreachable!("the actions computing a value end in it")
        };
        self.value(&flat, &value)
    }

    /// The maintenance schedule if running `actions` can leave rows to
    /// rebuild.
    fn rebuild_after(&self, actions: &[ResolvedAction]) -> Option<LoweredCommand> {
        let rebuild = actions.iter().any(leaves_rows_to_rebuild);
        rebuild.then(|| Command::RunSchedule(self.state.maintenance()).into())
    }

    fn schedule(&mut self, schedule: &ResolvedSchedule) -> Schedule {
        match schedule {
            ResolvedSchedule::Run(span, run) => {
                let until = run.until.as_ref().map(|facts| {
                    let facts = self.query(facts);
                    let Command::Check(_, facts) = self
                        .parse(&format!("(check {})", facts.join(" ")))
                        .pop()
                        .unwrap()
                    else {
                        unreachable!()
                    };
                    facts
                });
                Schedule::Sequence(
                    span.clone(),
                    vec![
                        Schedule::Run(
                            span.clone(),
                            RunConfig {
                                ruleset: run.ruleset.clone(),
                                until,
                            },
                        ),
                        self.state.maintenance(),
                    ],
                )
            }
            ResolvedSchedule::Sequence(span, items) => Schedule::Sequence(
                span.clone(),
                items.iter().map(|item| self.schedule(item)).collect(),
            ),
            ResolvedSchedule::Saturate(span, item) => {
                Schedule::Saturate(span.clone(), Box::new(self.schedule(item)))
            }
            ResolvedSchedule::Repeat(span, count, item) => {
                Schedule::Repeat(span.clone(), *count, Box::new(self.schedule(item)))
            }
        }
    }

    fn rule(&mut self, rule: &ResolvedRule) -> Vec<LoweredCommand> {
        let facts = self.query(&rule.body);
        let actions = self.actions(&rule.head.0);
        let ruleset = if rule.ruleset.is_empty() {
            String::new()
        } else {
            format!(":ruleset {}", rule.ruleset)
        };
        let eval = if rule.eval_mode.is_naive() {
            ":naive"
        } else {
            ""
        };
        let subsumed = if rule.include_subsumed {
            ":internal-include-subsumed"
        } else {
            ""
        };
        let code = format!(
            "(rule ({}) ({}) {ruleset} {eval} {subsumed} :name {})",
            facts.join(" "),
            actions.join(" "),
            Literal::String(rule.name.clone())
        );
        self.emit(&code, Some(Origin::Rule(rule.name.clone())))
    }

    /// Lower `source`, which follows `action` top-level actions of the
    /// program.
    ///
    /// The tables are rebuilt when a source command starts, and its lowering
    /// leaves them rebuilt: the maintenance schedule follows whatever can
    /// leave rows to rebuild. Every kind of command is named here, so a new
    /// one has to say how it keeps the tables rebuilt.
    fn command(&mut self, source: &ResolvedNCommand, action: usize) -> Vec<LoweredCommand> {
        match source {
            ResolvedNCommand::Sort {
                span,
                name,
                presort_and_args,
                unionable,
                ..
            } => {
                let (uf, primitives) = if presort_and_args.is_some() {
                    let rebuild = self.parser.symbol_gen.fresh("container_rebuild");
                    self.state.containers.insert(name.clone(), rebuild.clone());
                    let reads = None;
                    (None, Some(ContainerPrimitives { rebuild, reads }))
                } else {
                    (Some(self.parent(name)), None)
                };
                let sort = Command::Sort {
                    span: span.clone(),
                    name: name.clone(),
                    presort_and_args: presort_and_args.clone(),
                    uf,
                    unionable: *unionable,
                    primitives,
                };
                let mut commands = vec![sort.into()];
                if presort_and_args.is_none() {
                    commands.extend(self.declare_parent(name));
                }
                commands
            }
            ResolvedNCommand::Function(decl) => self.function(decl),
            ResolvedNCommand::NormRule { rule } => self.rule(rule),
            // Flattening made a block of each top-level action.
            ResolvedNCommand::CoreActions(actions) => {
                let lowered = self.actions(&actions.0);
                let code = format!("(begin {})", lowered.join(" "));
                let mut out = self.emit(&code, Some(Origin::Action(action)));
                out.extend(self.rebuild_after(&actions.0));
                out
            }
            ResolvedNCommand::Check(span, facts) => {
                let facts = self.query(facts);
                let mut check = self.parse(&format!("(check {})", facts.join(" ")));
                let Some(Command::Check(_, facts)) = check.pop() else {
                    unreachable!()
                };
                // A failure is reported where the source wrote the check.
                vec![Command::Check(span.clone(), facts).into()]
            }
            // The lowered schedule rebuilds after each of its runs.
            ResolvedNCommand::RunSchedule(schedule) => {
                vec![Command::RunSchedule(self.schedule(schedule)).into()]
            }
            // A `fail` is one command with no origin of its own. The engine
            // undoes what its commands wrote.
            ResolvedNCommand::Fail(span, nested) => {
                let mut out = Vec::new();
                for command in nested {
                    let lowered = self.command(command, action);
                    out.extend(lowered.into_iter().map(|item| item.command));
                }
                vec![Command::Fail(span.clone(), out).into()]
            }
            ResolvedNCommand::Extract(span, expr, variants) => {
                // The extraction reads rebuilt tables.
                let evaluated = [expr, variants];
                let evaluated =
                    evaluated.map(|expr| ResolvedAction::Expr(span.clone(), expr.clone()));
                let rebuild = self.rebuild_after(&evaluated);
                let mut actions = Vec::new();
                let value = match expr {
                    ResolvedExpr::Call(_, ResolvedCall::Func(func), args)
                        if func.subtype == FunctionSubtype::Custom && args.is_empty() =>
                    {
                        let value = self.fresh();
                        let root = &self.state.roots[&func.name];
                        actions.push(format!("(let {value} ({root}))"));
                        value
                    }
                    _ => {
                        let (lowered, value) = self.nested_value(expr);
                        actions.extend(lowered);
                        value
                    }
                };
                let (lowered, variants) = self.nested_value(variants);
                actions.extend(lowered);
                let mut out = self.emit(&actions.join(" "), None);
                out.extend(rebuild);
                let mut extract = self.parse(&format!("(extract {value} {variants})"));
                let Command::Extract(_, value, variants) = extract.pop().unwrap() else {
                    unreachable!()
                };
                out.push(Command::Extract(span.clone(), value, variants).into());
                out
            }
            // These write no rows. `pop` restores tables that `push` saved
            // between two commands.
            ResolvedNCommand::AddRuleset(..)
            | ResolvedNCommand::UnstableCombinedRuleset(..)
            | ResolvedNCommand::ProveExtract(..)
            | ResolvedNCommand::ProveExists(..)
            | ResolvedNCommand::PrintOverallStatistics(..)
            | ResolvedNCommand::PrintFunction(..)
            | ResolvedNCommand::PrintSize(..)
            | ResolvedNCommand::Push(..)
            | ResolvedNCommand::Pop(..) => vec![source.to_command().make_unresolved().into()],
            // The engine evaluates an output's expressions as actions, which
            // this pass does not see.
            ResolvedNCommand::Output { .. } => vec![
                source.to_command().make_unresolved().into(),
                Command::RunSchedule(self.state.maintenance()).into(),
            ],
            ResolvedNCommand::CoreAction(..)
            | ResolvedNCommand::LetBegin(..)
            | ResolvedNCommand::Input { .. } => {
                unreachable!("actions, global bindings, and inputs are lowered before congruence")
            }
            ResolvedNCommand::Index { .. } | ResolvedNCommand::UserDefined(..) => {
                unreachable!("the encodings reject index declarations and user-defined commands")
            }
        }
    }
}

/// `args` as the operands of a generated call.
fn operands(args: &[ResolvedExpr]) -> String {
    let args: Vec<_> = args.iter().map(ToString::to_string).collect();
    args.join(" ")
}

/// Whether running `action` at the top level can leave rows to rebuild. A
/// term built over leaders is already rebuilt. Every kind of action is named,
/// so a new one has to be placed; `true` is always safe.
fn leaves_rows_to_rebuild(action: &ResolvedAction) -> bool {
    fn container(expr: &ResolvedExpr) -> bool {
        expr.output_type().is_eq_container_sort()
            || matches!(expr, ResolvedExpr::Call(_, _, args) if args.iter().any(container))
    }
    match action {
        ResolvedAction::Expr(_, expr) | ResolvedAction::Let(_, _, expr) => container(expr),
        ResolvedAction::Set(_, _, args, value) => args.iter().chain(once(value)).any(container),
        ResolvedAction::Union(..) | ResolvedAction::Change(..) => true,
        ResolvedAction::Panic(..) => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::EGraph;
    use crate::passes::lower;
    use crate::proofs::proof_normal_form::proof_form;
    use rayon::iter::{ParallelBridge, ParallelIterator};

    #[test]
    fn lowered_program_executes_without_proof_instrumentation() {
        check_translation(
            "(datatype E (A) (B) (F E) (G E E))
            (F (A)) (G (A) (A))
            (union (A) (B))
            (rewrite (F x) (G x x))
            (run 2)
            (check (= (F (B)) (G (A) (B))))",
        );
    }

    #[test]
    fn lowered_merges_and_containers_preserve_source_checks() {
        check_translation(
            "(datatype E (A) (B) (F E))
            (sort EV (Vec E))
            (constructor Wrap (EV) E)
            (function score (E) i64 :merge (max old new))
            (set (score (A)) 1)
            (set (score (B)) 2)
            (Wrap (vec-of (A) (B)))
            (union (A) (B))
            (check (= (score (A)) 2))
            (check (= (Wrap (vec-of (A) (A))) (Wrap (vec-of (B) (B)))))",
        );
    }

    #[test]
    fn lowered_analysis_programs_preserve_source_checks() {
        check_translation(include_str!("../../../tests/intersection.egg"));
        check_translation(include_str!("../../../tests/web-demo/typecheck.egg"));
    }

    /// Runs every test program one command at a time under term encoding, up
    /// to its first error.
    #[test]
    fn every_command_leaves_the_tables_rebuilt() {
        let programs = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/**/*.egg");
        let programs = glob::glob(programs).unwrap().par_bridge();
        programs.for_each(|entry| {
            let path = entry.unwrap();
            // The programs under `proofs` need proof mode.
            if path.parent().unwrap().ends_with("proofs") {
                return;
            }
            let source = std::fs::read_to_string(&path).unwrap();
            let mut graph = EGraph::new_with_term_encoding();
            let Ok(commands) = graph.parse_program(None, &source) else {
                return;
            };
            for command in commands {
                let text = command.to_string();
                if graph.run_program(vec![command]).is_err() {
                    break;
                }
                let Some(state) = &graph.congruence_state else {
                    continue;
                };
                let maintenance = state.maintenance();
                let report = graph.run_schedule(&maintenance).unwrap();
                let file = path.display();
                assert!(!report.updated, "{file}: rows left to rebuild by {text}");
            }
        });
    }

    fn check_translation(source: &str) {
        let mut original = EGraph::default();
        original.parse_and_run_program(None, source).unwrap();
        let mut source_graph = EGraph::default();
        let parsed = source_graph
            .parser
            .get_program_from_string(None, source)
            .unwrap();
        let mut resolved = Vec::new();
        for command in parsed {
            resolved.extend(source_graph.resolve_command_before_proofs(command).unwrap());
        }
        let normalized = proof_form(resolved, &mut source_graph.parser.symbol_gen);
        let flat = lower(
            normalized,
            &mut source_graph.parser.symbol_gen,
            &mut source_graph.type_info.global_tables,
        );
        let mut state = CongruenceState::new(&mut source_graph.parser.symbol_gen);
        let program = CongruencePass::lower(
            &mut source_graph.parser,
            &source_graph.type_info,
            &mut state,
            flat,
            0,
        );
        let emitted = program
            .iter()
            .map(|item| item.command.to_string())
            .collect::<Vec<_>>()
            .join("\n");
        let mut lowered = EGraph::default();
        lowered.parser.symbol_gen = source_graph.parser.symbol_gen.clone();
        lowered.parser.ensure_no_reserved_symbols = false;
        lowered
            .run_program(program.into_iter().map(|item| item.command).collect())
            .unwrap();
        let mut finalize = EGraph::default();
        finalize.parser.symbol_gen = source_graph.parser.symbol_gen.clone();
        finalize.parser.ensure_no_reserved_symbols = false;
        let emitted = finalize
            .resolve_program(None, &emitted)
            .unwrap()
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("\n");
        let mut replay = EGraph::default();
        replay.parser.ensure_no_reserved_symbols = false;
        replay.parse_and_run_program(None, &emitted).unwrap();
    }
}
