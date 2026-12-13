#![doc = include_str!("mod.md")]

pub(crate) mod head;
mod maintain;

use crate::ast::{
    Change, Command, ContainerRebuildSpec, FunctionSubtype, Literal, Parser, ResolvedAction,
    ResolvedExpr, ResolvedExprExt, ResolvedFact, ResolvedNCommand, ResolvedRule, ResolvedSchedule,
    RunConfig, Schedule,
};
use crate::core::ResolvedCall;
use crate::typechecking::TypeInfo;
use crate::util::{FreshGen, HashMap, SymbolGen};
use crate::{ArcSort, Error};
use head::FlatHead;
use std::iter::once;
use std::slice::from_ref;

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
}

pub(crate) struct CongruencePass<'a> {
    parser: &'a mut Parser,
    syntax_parser: Parser,
    types: &'a TypeInfo,
    state: &'a mut CongruenceState,
    pending: Vec<LoweredCommand>,
    origins: HashMap<String, Origin>,
}

impl<'a> CongruencePass<'a> {
    pub(crate) fn lower(
        parser: &'a mut Parser,
        types: &'a TypeInfo,
        state: &'a mut CongruenceState,
        commands: Vec<ResolvedNCommand>,
        first_action: usize,
    ) -> Result<Vec<LoweredCommand>, Error> {
        let mut pass = Self {
            parser,
            syntax_parser: Parser::default(),
            types,
            state,
            pending: Vec::new(),
            origins: HashMap::default(),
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
            out.extend(
                pass.parse(&header)
                    .into_iter()
                    .map(|command| LoweredCommand {
                        command,
                        origin: None,
                    }),
            );
            pass.state.declared = true;
        }
        let mut next_action = first_action;
        for command in commands {
            let rebuild = !skips_rebuild(&command);
            let action = next_action;
            if matches!(command, ResolvedNCommand::CoreAction(_)) {
                next_action += 1;
            }
            let lowered = pass.command(&command)?;
            out.append(&mut pass.pending);
            out.extend(pass.tag(lowered, command, action));
            if rebuild {
                out.push(LoweredCommand {
                    command: Command::RunSchedule(pass.maintenance()),
                    origin: None,
                });
            }
        }
        Ok(out)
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

    fn query_expr(&mut self, expr: &ResolvedExpr, facts: &mut Vec<String>) -> String {
        let ResolvedExpr::Call(_, call, args) = expr else {
            return expr.to_string();
        };
        let args: Vec<_> = args.iter().map(|arg| self.query_expr(arg, facts)).collect();
        let result = self.fresh();
        facts.push(format!("(= {result} ({} {}))", call.name(), args.join(" ")));
        result
    }

    fn query(&mut self, source: &[ResolvedFact]) -> Vec<String> {
        let mut facts = Vec::new();
        for fact in source {
            match fact {
                ResolvedFact::Eq(_, lhs, rhs) => {
                    let lhs = self.query_expr(lhs, &mut facts);
                    let rhs = self.query_expr(rhs, &mut facts);
                    facts.push(format!("(= {lhs} {rhs})"));
                }
                ResolvedFact::Fact(expr) => {
                    self.query_expr(expr, &mut facts);
                }
            }
        }
        facts
    }

    /// Lower `source` in the order of its [`FlatHead`]. Also returns the
    /// value of its last expression action, if it has one.
    fn head(&mut self, source: &[ResolvedAction]) -> (Vec<String>, Option<String>) {
        let head = FlatHead::new(source, &mut || self.parser.symbol_gen.fresh("cv"));
        let operands = |args: &[ResolvedExpr]| {
            let args: Vec<_> = args.iter().map(ToString::to_string).collect();
            args.join(" ")
        };
        let mut out = Vec::new();
        let mut value = None;
        for action in &head.actions {
            match action {
                ResolvedAction::Let(_, var, ResolvedExpr::Call(_, call, args)) => {
                    let args = operands(args);
                    let var = &var.name;
                    if let Some(into) = head.construct_into.get(var) {
                        let target = &into.target;
                        out.push(format!("(set ({} {args}) {target})", call.name()));
                        out.push(format!("(let {var} {target})"));
                    } else {
                        let name = match call {
                            ResolvedCall::Func(func)
                                if func.subtype == FunctionSubtype::Constructor =>
                            {
                                self.state.interners[&func.name].as_str()
                            }
                            _ => call.name(),
                        };
                        out.push(format!("(let {var} ({name} {args}))"));
                    }
                }
                ResolvedAction::Let(_, var, value) => {
                    out.push(format!("(let {} {value})", var.name));
                }
                ResolvedAction::Set(_, call, args, value) => {
                    out.push(format!(
                        "(set ({} {}) {value})",
                        call.name(),
                        operands(args)
                    ));
                }
                ResolvedAction::Union(_, lhs, rhs) => {
                    let parent = self.parent(lhs.output_type().name());
                    out.push(format!(
                        "(set ({parent} (ordering-max {lhs} {rhs})) (ordering-min {lhs} {rhs}))"
                    ));
                }
                ResolvedAction::Change(_, Change::Delete, call, args) => {
                    out.push(format!("(delete ({} {}))", call.name(), operands(args)));
                }
                ResolvedAction::Change(_, Change::Subsume, call, args) => {
                    let ResolvedCall::Func(func) = call else {
                        unreachable!("resolved change names a function")
                    };
                    let marker = self.subsume_marker(func);
                    out.push(format!("(set ({marker} {}) ())", operands(args)));
                }
                ResolvedAction::Expr(_, expr) => value = Some(expr.to_string()),
                ResolvedAction::Panic(..) => out.push(action.to_string()),
            }
        }
        (out, value)
    }

    fn actions(&mut self, source: &[ResolvedAction]) -> Vec<String> {
        self.head(source).0
    }

    /// Lower `expr` to the actions computing it and the variable or literal
    /// holding its value.
    fn value(&mut self, expr: &ResolvedExpr) -> (Vec<String>, String) {
        let (actions, value) = self.head(&[ResolvedAction::Expr(expr.span(), expr.clone())]);
        (actions, value.expect("an expression action has a value"))
    }

    fn maintenance(&mut self) -> Schedule {
        let code = format!(
            "(run-schedule (seq (saturate {} (saturate {}) {}) {}))",
            self.state.cleanup,
            self.state.compression,
            self.state.rebuilding,
            self.state.subsumption
        );
        let Command::RunSchedule(schedule) = self.parse(&code).pop().unwrap() else {
            unreachable!()
        };
        schedule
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
                        self.maintenance(),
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

    fn rule(&mut self, rule: &ResolvedRule) -> Vec<Command> {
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
        self.parse(&format!(
            "(rule ({}) ({}) {ruleset} {eval} {subsumed} :name {})",
            facts.join(" "),
            actions.join(" "),
            Literal::String(rule.name.clone())
        ))
    }

    /// Pair each command `source` was lowered to with what its firings mean.
    /// `action` is the number of the next top-level action before `source`.
    fn tag(
        &mut self,
        lowered: Vec<Command>,
        source: ResolvedNCommand,
        action: usize,
    ) -> Vec<LoweredCommand> {
        let merge = match &source {
            ResolvedNCommand::Sort { .. } => Some(Origin::ParentCollision),
            ResolvedNCommand::Function(decl) if decl.subtype == FunctionSubtype::Constructor => {
                Some(Origin::ViewCollision)
            }
            ResolvedNCommand::Function(decl) => Some(Origin::Merge(decl.name.clone())),
            _ => None,
        };
        let ran =
            matches!(source, ResolvedNCommand::CoreAction(_)).then_some(Origin::Action(action));
        let mut fired = match source {
            ResolvedNCommand::NormRule { rule } => Some(Origin::Rule(rule.name)),
            _ => None,
        };
        lowered
            .into_iter()
            .map(|command| {
                let origin = match &command {
                    Command::Rule { rule } => {
                        self.origins.remove(&rule.name).or_else(|| fired.take())
                    }
                    Command::Function { merge: Some(_), .. } => merge.clone(),
                    Command::Actions(_) => ran.clone(),
                    _ => None,
                };
                LoweredCommand { command, origin }
            })
            .collect()
    }

    fn command(&mut self, source: &ResolvedNCommand) -> Result<Vec<Command>, Error> {
        let commands = match source {
            ResolvedNCommand::Sort {
                span,
                name,
                presort_and_args,
                unionable,
                ..
            } => {
                let (uf, container_rebuild) = if presort_and_args.is_some() {
                    let primitive = self.parser.symbol_gen.fresh("container_rebuild");
                    self.state
                        .containers
                        .insert(name.clone(), primitive.clone());
                    (
                        None,
                        Some(ContainerRebuildSpec {
                            internal_rebuild_prim: primitive,
                            internal_read_trace: None,
                        }),
                    )
                } else {
                    let uf = (self.parent(name), Some(self.canonicalizer(name)));
                    (Some(uf), None)
                };
                let mut commands = vec![Command::Sort {
                    span: span.clone(),
                    name: name.clone(),
                    presort_and_args: presort_and_args.clone(),
                    uf,
                    unionable: *unionable,
                    container_rebuild,
                }];
                if presort_and_args.is_none() {
                    commands.extend(self.declare_parent(name));
                }
                commands
            }
            ResolvedNCommand::Function(decl) => self.function(decl),
            ResolvedNCommand::NormRule { rule } => self.rule(rule),
            ResolvedNCommand::CoreAction(action) => {
                let actions = self.actions(from_ref(action));
                self.parse(&format!("(begin {})", actions.join(" ")))
            }
            ResolvedNCommand::CoreActions(actions) => {
                let actions = self.actions(&actions.0);
                self.parse(&format!("(begin {})", actions.join(" ")))
            }
            ResolvedNCommand::Check(span, facts) => {
                let facts = self.query(facts);
                let mut check = self.parse(&format!("(check {})", facts.join(" ")));
                let Some(Command::Check(_, facts)) = check.pop() else {
                    unreachable!()
                };
                // A failure is reported where the source wrote the check.
                vec![Command::Check(span.clone(), facts)]
            }
            ResolvedNCommand::RunSchedule(schedule) => {
                vec![Command::RunSchedule(self.schedule(schedule))]
            }
            ResolvedNCommand::Fail(span, nested) => {
                let mut out = Vec::new();
                for command in nested {
                    out.extend(self.command(command)?);
                    if !matches!(command, ResolvedNCommand::Check(..)) && !skips_rebuild(command) {
                        out.push(Command::RunSchedule(self.maintenance()));
                    }
                }
                vec![Command::Fail(span.clone(), out)]
            }
            ResolvedNCommand::Extract(span, expr, variants) => {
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
                        let (lowered, value) = self.value(expr);
                        actions.extend(lowered);
                        value
                    }
                };
                let (lowered, variants) = self.value(variants);
                actions.extend(lowered);
                let mut out = self.parse(&actions.join(" "));
                out.push(Command::RunSchedule(self.maintenance()));
                let mut extract = self.parse(&format!("(extract {value} {variants})"));
                let Command::Extract(_, value, variants) = extract.pop().unwrap() else {
                    unreachable!()
                };
                out.push(Command::Extract(span.clone(), value, variants));
                out
            }
            ResolvedNCommand::LetBegin(..) => {
                unreachable!("global bindings are lowered before congruence")
            }
            _ => vec![source.to_command().make_unresolved()],
        };
        Ok(commands)
    }
}

fn skips_rebuild(command: &ResolvedNCommand) -> bool {
    fn container(expr: &ResolvedExpr) -> bool {
        expr.output_type().is_eq_container_sort()
            || matches!(expr, ResolvedExpr::Call(_, _, args) if args.iter().any(container))
    }
    fn action(action: &ResolvedAction) -> bool {
        match action {
            ResolvedAction::Expr(_, expr) | ResolvedAction::Let(_, _, expr) => !container(expr),
            ResolvedAction::Set(_, _, args, value) => {
                !args.iter().chain(once(value)).any(container)
            }
            _ => false,
        }
    }
    match command {
        ResolvedNCommand::Sort { .. }
        | ResolvedNCommand::Function(..)
        | ResolvedNCommand::NormRule { .. }
        | ResolvedNCommand::AddRuleset(..)
        | ResolvedNCommand::UnstableCombinedRuleset(..)
        | ResolvedNCommand::Fail(..) => true,
        ResolvedNCommand::CoreAction(item) => action(item),
        ResolvedNCommand::CoreActions(items) => items.0.iter().all(action),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::EGraph;
    use crate::proofs::flatten::flatten_program;
    use crate::proofs::proof_normal_form::proof_form;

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
        check_translation(include_str!("../../tests/intersection.egg"));
        check_translation(include_str!("../../tests/web-demo/typecheck.egg"));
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
        let flat = flatten_program(normalized);
        let mut state = CongruenceState::new(&mut source_graph.parser.symbol_gen);
        let program = CongruencePass::lower(
            &mut source_graph.parser,
            &source_graph.type_info,
            &mut state,
            flat,
            0,
        )
        .unwrap();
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
