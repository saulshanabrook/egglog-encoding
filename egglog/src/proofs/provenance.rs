#![doc = include_str!("proof_recording.md")]

use crate::ast::{
    Action, Command, Expr, Fact, FunctionRole, GenericActions, GenericMerge, Literal, Parser,
    RuleEvalMode, Schema,
};
use crate::span;
use crate::util::{FreshGen, HashMap, SymbolGen};
use std::iter::once;
use std::mem::take;

use super::proof_fresh::{
    mint_prim_name, retained_mint_prim_name, selected_row_prim_name, view_proof_prim_name,
};

/// The compiled block whose effects a record names.
#[derive(Clone)]
pub(crate) struct Block {
    pub query: Vec<Fact>,
    pub actions: Vec<Action>,
    pub command: usize,
}

pub(crate) struct RecordedProgram {
    pub commands: Vec<Command>,
    pub blocks: HashMap<String, Block>,
    pub records: HashMap<String, Record>,
    pub sites: HashMap<(String, usize), String>,
}

/// The row and dependency columns of one record relation.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) struct Record {
    pub columns: usize,
    pub dependencies: usize,
    pub traces: usize,
    pub read_chain: bool,
    pub omits_keys: bool,
}

#[derive(Clone)]
struct Table {
    schema: Schema,
    interner: bool,
}

#[derive(Clone)]
pub(crate) struct State {
    pub sort: String,
    pub missing: String,
    pub read_dependency: String,
    trace_sort: String,
    trace_readers: HashMap<String, String>,
    tables: HashMap<String, Table>,
    indexes: HashMap<String, String>,
    readers: HashMap<String, String>,
    schemas: HashMap<(Vec<String>, Record), String>,
    declared: bool,
    pub next_block: usize,
    pub force_naive: bool,
}

impl State {
    pub(crate) fn new(sort: String, names: &mut SymbolGen) -> Self {
        Self {
            sort,
            missing: names.fresh("Missing"),
            read_dependency: names.fresh("ReadDependency"),
            trace_sort: names.fresh("ReadTrace"),
            trace_readers: HashMap::default(),
            tables: HashMap::default(),
            indexes: HashMap::default(),
            readers: HashMap::default(),
            schemas: HashMap::default(),
            declared: false,
            next_block: 0,
            force_naive: false,
        }
    }
}

enum RecordId {
    Fresh,
    Selected(Expr, Expr),
    Retained(Expr),
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum Atom {
    Variable(String),
    Literal(Literal),
}

#[derive(Default)]
struct Context {
    name: String,
    dependencies: Vec<Expr>,
    traces: Vec<Expr>,
    next_site: i64,
    needs_read_context: bool,
    read_chain: Option<Expr>,
    aliases: HashMap<String, Expr>,
    interns: HashMap<(String, Vec<Atom>), (Expr, Expr)>,
}

struct Instrument<'a> {
    parser: &'a mut Parser,
    state: &'a mut State,
    declarations: Vec<Command>,
    records: HashMap<String, Record>,
    sites: HashMap<(String, usize), String>,
}

pub(crate) fn instrument(
    program: Vec<Command>,
    parser: &mut Parser,
    state: &mut State,
) -> RecordedProgram {
    let mut pass = Instrument {
        parser,
        state,
        declarations: Vec::new(),
        records: HashMap::default(),
        sites: HashMap::default(),
    };
    let mut commands = Vec::new();
    let mut blocks = HashMap::default();
    if !pass.state.declared {
        let sort = pass.state.sort.clone();
        let missing = pass.state.missing.clone();
        let trace_sort = pass.state.trace_sort.clone();
        let read_dependency = pass.state.read_dependency.clone();
        commands.extend(pass.parse(&format!(
            "(sort {sort}) (constructor {missing} () {sort} :internal-hidden) (sort {trace_sort} (Vec {sort})) (function {read_dependency} ({sort} {sort} {sort}) Unit :no-merge :internal-hidden :internal-role term-node)"
        )));
        pass.state.declared = true;
    }
    for (index, source) in program.into_iter().enumerate() {
        let (command, block) = pass.command(source);
        commands.append(&mut pass.declarations);
        commands.push(command);
        if let Some((name, query, actions)) = block {
            blocks.insert(
                name,
                Block {
                    query,
                    actions,
                    command: index,
                },
            );
        }
    }
    RecordedProgram {
        commands,
        blocks,
        records: pass.records,
        sites: pass.sites,
    }
}

fn variable(name: impl Into<String>) -> Expr {
    Expr::Var(span!(), name.into())
}
fn call(name: impl Into<String>, args: Vec<Expr>) -> Expr {
    Expr::Call(span!(), name.into(), args)
}
fn tuple(mut fields: Vec<Expr>) -> Expr {
    if fields.len() == 1 {
        fields.pop().unwrap()
    } else {
        call("values", fields)
    }
}
fn fields(value: Expr) -> Vec<Expr> {
    match value {
        Expr::Call(_, name, args) if name == "values" => args,
        other => vec![other],
    }
}

impl Instrument<'_> {
    fn fresh(&mut self) -> String {
        self.parser.symbol_gen.fresh("evidence")
    }
    fn absent(&self) -> Expr {
        call(self.state.missing.clone(), Vec::new())
    }
    fn parse(&mut self, code: &str) -> Vec<Command> {
        let mut parser = Parser::default();
        parser.ensure_no_reserved_symbols = false;
        parser
            .get_program_from_string(None, code)
            .expect("generated provenance program must parse")
    }

    fn query(&mut self, facts: &mut Vec<Fact>) -> (Vec<Expr>, Vec<Expr>) {
        let mut dependencies = Vec::new();
        let mut traces = Vec::new();
        let mut trace_facts = Vec::new();
        for fact in facts.iter_mut() {
            if let Fact::Eq(_, _, Expr::Call(_, name, args)) = &*fact
                && let Some(reader) = self.state.trace_readers.get(name).cloned()
            {
                let trace = variable(self.fresh());
                trace_facts.push(Fact::Eq(span!(), trace.clone(), call(reader, args.clone())));
                traces.push(trace);
            }
            if let Fact::Fact(call @ Expr::Call(_, name, _)) = &*fact
                && let Some(table) = self.state.tables.get(name)
            {
                let count = table.schema.outputs.len();
                let mut outputs: Vec<_> = (0..count).map(|_| variable(self.fresh())).collect();
                let proof = variable(self.fresh());
                outputs.push(proof.clone());
                *fact = Fact::Eq(span!(), tuple(outputs), call.clone());
                dependencies.push(proof);
                continue;
            }
            match fact {
                Fact::Eq(_, output, Expr::Call(_, name, _))
                    if self.state.tables.contains_key(name) =>
                {
                    let evidence = variable(self.fresh());
                    let mut values = fields(output.clone());
                    values.push(evidence.clone());
                    *output = tuple(values);
                    dependencies.push(evidence);
                }
                Fact::Fact(Expr::Call(_, name, args)) if self.state.indexes.contains_key(name) => {
                    let evidence = variable(self.fresh());
                    args.push(evidence.clone());
                    dependencies.push(evidence);
                }
                _ => {}
            }
        }
        facts.extend(trace_facts);
        (dependencies, traces)
    }

    fn schema(
        &mut self,
        table: &str,
        dependencies: usize,
        traces: usize,
        omits_keys: bool,
        read_chain: bool,
    ) -> String {
        let table_schema = &self.state.tables[table].schema;
        let record = Record {
            columns: if omits_keys {
                0
            } else {
                table_schema.input.len()
            } + table_schema.outputs.len(),
            dependencies,
            traces,
            omits_keys,
            read_chain,
        };
        let sort = self.state.sort.clone();
        let mut input = vec!["String".to_owned(), "i64".to_owned()];
        if !omits_keys {
            input.extend(table_schema.input.iter().cloned());
        }
        input.extend(table_schema.outputs.iter().cloned());
        input.extend((0..dependencies).map(|_| sort.clone()));
        input.extend(read_chain.then(|| sort.clone()));
        input.extend((0..traces).map(|_| self.state.trace_sort.clone()));
        input.push(sort);
        let key = (input.clone(), record.clone());
        if let Some(name) = self.state.schemas.get(&key) {
            return name.clone();
        }
        let name = self.parser.symbol_gen.fresh("RecordedRow");
        self.declarations.push(Command::Function {
            span: span!(),
            name: name.clone(),
            schema: Schema {
                input,
                outputs: vec!["Unit".into()],
            },
            merge: None,
            hidden: true,
            role: FunctionRole::TermNode,
            unextractable: false,
            identity_vals: None,
            cost: None,
        });
        self.records.insert(name.clone(), record);
        self.state.schemas.insert(key, name.clone());
        name
    }

    fn record(
        &mut self,
        context: &Context,
        table: &str,
        site: i64,
        row: Vec<Expr>,
        id: RecordId,
        out: &mut Vec<Action>,
    ) -> Expr {
        self.sites
            .insert((context.name.clone(), site as usize), table.to_owned());
        let schema = &self.state.tables[table].schema;
        let omits_keys = !schema.input.is_empty() && row.len() == schema.outputs.len();
        let relation = self.schema(
            table,
            context.dependencies.len(),
            context.traces.len(),
            omits_keys,
            context.read_chain.is_some(),
        );
        let mut fields = vec![
            Expr::Lit(span!(), Literal::String(context.name.clone())),
            Expr::Lit(span!(), Literal::Int(site)),
        ];
        fields.extend(row);
        fields.extend(context.dependencies.iter().cloned());
        fields.extend(context.read_chain.iter().cloned());
        fields.extend(context.traces.iter().cloned());
        if let RecordId::Selected(candidate, selected) = id {
            fields.splice(0..0, [candidate, selected.clone()]);
            out.push(Action::Let(
                span!(),
                self.fresh(),
                call(selected_row_prim_name(&relation), fields),
            ));
            selected
        } else {
            let primitive = if let RecordId::Retained(retained) = id {
                fields.splice(0..0, [retained, self.absent()]);
                retained_mint_prim_name(&relation)
            } else {
                mint_prim_name(&relation)
            };
            let id = self.fresh();
            out.push(Action::Let(span!(), id.clone(), call(primitive, fields)));
            variable(id)
        }
    }

    fn read(&mut self, evidence: Expr, context: &mut Context, out: &mut Vec<Action>) {
        if let Some(previous) = &context.read_chain {
            let next = self.fresh();
            out.push(Action::Let(
                span!(),
                next.clone(),
                call(
                    mint_prim_name(&self.state.read_dependency),
                    vec![previous.clone(), evidence],
                ),
            ));
            context.read_chain = Some(variable(next));
        } else {
            context.dependencies.push(evidence);
        }
    }

    fn expression(&mut self, expr: Expr, context: &mut Context, out: &mut Vec<Action>) -> Expr {
        if let Expr::Var(_, name) = &expr {
            return context.aliases.get(name).cloned().unwrap_or(expr);
        }
        let Expr::Call(span, name, args) = expr else {
            return expr;
        };
        let args: Vec<_> = args
            .into_iter()
            .map(|arg| self.expression(arg, context, out))
            .collect();
        if let Some(table) = name
            .strip_prefix("intern-")
            .and_then(|name| name.strip_suffix('!'))
            && self
                .state
                .tables
                .get(table)
                .is_some_and(|table| table.interner)
        {
            let table = table.to_owned();
            let site = context.next_site;
            context.next_site += 1;
            let key = args
                .iter()
                .map(|arg| match arg {
                    Expr::Var(_, name) => Some(Atom::Variable(name.clone())),
                    Expr::Lit(_, value) => Some(Atom::Literal(value.clone())),
                    Expr::Call(..) => None,
                })
                .collect::<Option<Vec<_>>>()
                .map(|args| (table.clone(), args));
            if let Some(key) = &key
                && let Some((value, evidence)) = context.interns.get(key).cloned()
            {
                self.read(evidence, context, out);
                return value;
            }
            let id = self.fresh();
            out.push(Action::Let(
                span.clone(),
                id.clone(),
                call(
                    "get-fresh!",
                    vec![Expr::Lit(
                        span.clone(),
                        Literal::String(self.state.sort.clone()),
                    )],
                ),
            ));
            let mut inputs = args.clone();
            inputs.push(variable(id.clone()));
            let value = self.fresh();
            out.push(Action::Let(
                span.clone(),
                value.clone(),
                Expr::Call(span.clone(), name, inputs),
            ));
            let observed = self.fresh();
            let mut read = args.clone();
            read.push(variable(id.clone()));
            out.push(Action::Let(
                span.clone(),
                observed.clone(),
                call(view_proof_prim_name(&table), read),
            ));
            let mut row = args;
            row.push(variable(value.clone()));
            self.record(
                context,
                &table,
                site,
                row,
                RecordId::Selected(variable(id), variable(observed.clone())),
                out,
            );
            self.read(variable(observed.clone()), context, out);
            if let Some(key) = key {
                context
                    .interns
                    .insert(key, (variable(value.clone()), variable(observed)));
            }
            return variable(value);
        }
        // Unclassified primitives may write tables read by an interner.
        context.interns.clear();
        if let Some(reader) = self.state.trace_readers.get(&name).cloned() {
            let trace = self.fresh();
            out.push(Action::Let(
                span.clone(),
                trace.clone(),
                call(reader, args.clone()),
            ));
            context.traces.push(variable(trace));
            context.needs_read_context = true;
        }
        let direct_read = self.state.tables.contains_key(&name);
        context.needs_read_context |= direct_read || name.starts_with("view-root-");
        let table = if direct_read {
            Some(name.clone())
        } else {
            self.state.readers.get(&name).cloned()
        };
        if let Some(table) = table {
            let evidence = self.fresh();
            let mut keys = args[..self.state.tables[&table].schema.input.len()].to_vec();
            keys.push(self.absent());
            out.push(Action::Let(
                span.clone(),
                evidence.clone(),
                call(view_proof_prim_name(&table), keys),
            ));
            self.read(variable(evidence), context, out);
        }
        Expr::Call(
            span,
            if direct_read {
                format!("view-root-{name}")
            } else {
                name
            },
            args,
        )
    }

    fn actions(&mut self, actions: Vec<Action>, context: &mut Context) -> Vec<Action> {
        if actions.len() > 16 && context.read_chain.is_none() {
            context.read_chain = Some(self.absent());
        }
        let mut out = Vec::new();
        for action in actions {
            match action {
                Action::Let(span, name, expr) => {
                    let expr = self.expression(expr, context, &mut out);
                    if matches!(expr, Expr::Var(..) | Expr::Lit(..)) {
                        context.aliases.insert(name, expr);
                    } else {
                        out.push(Action::Let(span, name, expr));
                    }
                }
                Action::Set(span, table, args, value) => {
                    let args: Vec<_> = args
                        .into_iter()
                        .map(|arg| self.expression(arg, context, &mut out))
                        .collect();
                    let value = self.expression(value, context, &mut out);
                    if self.state.tables.contains_key(&table) {
                        let site = context.next_site;
                        context.next_site += 1;
                        let mut values = fields(value);
                        let row = args.iter().cloned().chain(values.iter().cloned()).collect();
                        let proof =
                            self.record(context, &table, site, row, RecordId::Fresh, &mut out);
                        values.push(proof);
                        out.push(Action::Set(span, table, args, tuple(values)));
                    } else {
                        out.push(Action::Set(span, table, args, value));
                    }
                    context.interns.clear();
                }
                Action::Change(span, change, name, args) => {
                    let args = args
                        .into_iter()
                        .map(|arg| self.expression(arg, context, &mut out))
                        .collect();
                    out.push(Action::Change(span, change, name, args));
                    context.interns.clear();
                }
                Action::Expr(span, expr) => {
                    let expr = self.expression(expr, context, &mut out);
                    out.push(Action::Expr(span, expr));
                }
                Action::Union(..) => panic!("provenance expects equality to have been lowered"),
                action @ Action::Panic(..) => out.push(action),
            }
        }
        out
    }

    fn command(
        &mut self,
        mut command: Command,
    ) -> (Command, Option<(String, Vec<Fact>, Vec<Action>)>) {
        let mut block = None;
        match &mut command {
            Command::Sort {
                uf: Some((parent, _)),
                ..
            } => {
                self.state
                    .readers
                    .insert(format!("{parent}_canon"), parent.clone());
            }
            Command::Sort {
                container_rebuild: Some(spec),
                ..
            } => {
                let trace = self.parser.symbol_gen.fresh("read_trace");
                self.state
                    .trace_readers
                    .insert(spec.internal_rebuild_prim.clone(), trace.clone());
                spec.internal_read_trace = Some(Box::new((trace, self.state.trace_sort.clone())));
            }
            Command::Function {
                name,
                schema,
                merge,
                role,
                identity_vals,
                ..
            } => {
                let table = Table {
                    schema: schema.clone(),
                    interner: role.is_view(),
                };
                self.state.tables.insert(name.clone(), table);
                self.state
                    .readers
                    .insert(format!("view-root-{name}"), name.clone());
                let noutputs = schema.outputs.len();
                schema.outputs.push(self.state.sort.clone());
                *identity_vals = Some(noutputs);
                if role.is_global() {
                    *role = FunctionRole::GlobalView;
                }
                if let Some(merge) = merge {
                    block = Some((
                        format!("merge:{name}"),
                        Vec::new(),
                        merge
                            .actions
                            .0
                            .iter()
                            .cloned()
                            .chain(once(Action::Expr(span!(), merge.result.clone())))
                            .collect(),
                    ));
                    let mut context = Context {
                        name: format!("merge:{name}"),
                        dependencies: vec![
                            variable(format!("old{noutputs}")),
                            variable(format!("new{noutputs}")),
                        ],
                        ..Default::default()
                    };
                    let rename = |name: String| match name.as_str() {
                        "old" if noutputs == 1 => "old0".to_owned(),
                        "new" if noutputs == 1 => "new0".to_owned(),
                        _ => name,
                    };
                    let mut actions = self.actions(
                        take(&mut merge.actions.0)
                            .into_iter()
                            .map(|action| {
                                action.map_symbols(&mut |name| name, &mut |name| rename(name))
                            })
                            .collect(),
                        &mut context,
                    );
                    let result = merge
                        .result
                        .clone()
                        .map_symbols(&mut |name| name, &mut |name| rename(name));
                    let result = self.expression(result, &mut context, &mut actions);
                    // Merge records omit the unchanged key, recovered from either premise.
                    let site = context.next_site;
                    let values = fields(result.clone());
                    let mut outputs = fields(result);
                    let selected = match outputs.as_slice() {
                        [Expr::Var(_, name)] if name == "old0" => Some(variable("old1")),
                        [Expr::Var(_, name)] if name == "new0" => Some(variable("new1")),
                        [Expr::Call(_, name, args)]
                            if matches!(name.as_str(), "ordering-min" | "ordering-max")
                                && args.len() == 2
                                && matches!((&args[0], &args[1]), (Expr::Var(_, left), Expr::Var(_, right))
                                if (left == "old0" && right == "new0") || (left == "new0" && right == "old0")) =>
                        {
                            Some(call(
                                "select-eq",
                                vec![
                                    outputs[0].clone(),
                                    variable("old0"),
                                    variable("old1"),
                                    variable("new1"),
                                ],
                            ))
                        }
                        _ => None,
                    };
                    let proof = if let Some(selected) = selected {
                        selected
                    } else {
                        // A selected input already proves the result. Reuse it
                        // to avoid proof-only changes in recursive rules.
                        let mut retained = self.absent();
                        for prefix in ["new", "old"] {
                            let mut selected = variable(format!("{prefix}{noutputs}"));
                            for (index, value) in outputs.iter().enumerate().rev() {
                                selected = call(
                                    "select-eq",
                                    vec![
                                        value.clone(),
                                        variable(format!("{prefix}{index}")),
                                        selected,
                                        retained.clone(),
                                    ],
                                );
                            }
                            retained = selected;
                        }
                        self.record(
                            &context,
                            name,
                            site,
                            values,
                            RecordId::Retained(retained),
                            &mut actions,
                        )
                    };
                    outputs.push(proof);
                    *merge = GenericMerge {
                        actions: GenericActions(actions),
                        result: tuple(outputs),
                    };
                }
            }
            Command::Index { name, function, .. } => {
                self.state.indexes.insert(name.clone(), function.clone());
            }
            Command::Rule { rule } => {
                let name = format!("rule:{}", self.state.next_block);
                self.state.next_block += 1;
                block = Some((name.clone(), rule.body.clone(), rule.head.0.clone()));
                let (dependencies, traces) = self.query(&mut rule.body);
                let mut context = Context {
                    name,
                    dependencies,
                    traces,
                    ..Default::default()
                };
                rule.head.0 = self.actions(take(&mut rule.head.0), &mut context);
                if !rule.eval_mode.is_naive() {
                    if self.state.force_naive {
                        rule.eval_mode = RuleEvalMode::Naive;
                    } else if context.needs_read_context || !context.traces.is_empty() {
                        rule.eval_mode = RuleEvalMode::UnsafeSeminaive;
                    }
                }
            }
            Command::Actions(actions) => {
                let name = format!("action:{}", self.state.next_block);
                self.state.next_block += 1;
                block = Some((name.clone(), Vec::new(), actions.0.clone()));
                let mut context = Context {
                    name,
                    ..Default::default()
                };
                actions.0 = self.actions(take(&mut actions.0), &mut context);
            }
            Command::Action(action) => {
                if let Action::Let(span, name, expr) = action {
                    let block_name = format!("action:{}", self.state.next_block);
                    self.state.next_block += 1;
                    let mut context = Context {
                        name: block_name.clone(),
                        ..Default::default()
                    };
                    let mut actions = Vec::new();
                    let value = self.expression(expr.clone(), &mut context, &mut actions);
                    actions.push(Action::Expr(span.clone(), value));
                    return (
                        Command::LetBegin(span.clone(), name.clone(), GenericActions(actions)),
                        Some((block_name, Vec::new(), vec![action.clone()])),
                    );
                }
                return self.command(Command::Actions(GenericActions(vec![action.clone()])));
            }
            Command::Check(_, facts) => {
                self.query(facts);
            }
            Command::RunSchedule(schedule) => {
                *schedule = schedule.clone().visit_queries(&mut |mut facts| {
                    self.query(&mut facts);
                    facts
                });
            }
            Command::Fail(_, nested) => {
                *nested = nested
                    .drain(..)
                    .flat_map(|command| match self.command(command).0 {
                        Command::LetBegin(span, name, mut actions) => {
                            let Some(Action::Expr(_, value)) = actions.0.pop() else {
                                unreachable!()
                            };
                            actions.0.push(Action::Let(span, name, value));
                            actions.0.into_iter().map(Command::Action).collect()
                        }
                        command => vec![command],
                    })
                    .collect();
            }
            _ => {}
        }
        (command, block)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::EGraph;
    use crate::ast::{ResolvedNCommand, sanitize_internal_names};
    use crate::congruence::{Origin, Pass as CongruencePass, State as CongruenceState};
    use crate::proofs::congruence_provenance::lift;
    use crate::proofs::flatten::flatten_program;
    use crate::proofs::proof_normal_form::proof_form;
    use crate::proofs::provenance_extraction::Derivations;

    fn run(
        mut graph: EGraph,
        program: Vec<Command>,
        source: Option<(Vec<Origin>, Vec<ResolvedNCommand>)>,
    ) {
        let ordinary_tables: Vec<_> = program
            .iter()
            .filter_map(|command| match command {
                Command::Function { name, role, .. } if *role == FunctionRole::Ordinary => {
                    Some(name.clone())
                }
                _ => None,
            })
            .collect();
        let mut state = State::new(
            graph.proof_state.proof_names.proof_datatype.clone(),
            &mut graph.parser.symbol_gen,
        );
        let program = instrument(program, &mut graph.parser, &mut state);
        let emitted = program
            .commands
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("\n");
        let sanitized = sanitize_internal_names(&program.commands)
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("\n");
        graph.parser.ensure_no_reserved_symbols = false;
        graph.run_program(program.commands).unwrap();
        for name in ordinary_tables {
            assert!(!graph.functions[&name].can_subsume());
        }
        for function in graph.functions.values().filter(|function| {
            function.func_type.outputs.len() == 2
                && function.func_type.outputs[1].name() == state.sort
        }) {
            let mut roots = Vec::new();
            graph.backend.for_each(function.backend_id, |row| {
                roots.push(row.vals[function.func_type.input.len() + 1]);
            });
            let (derivations, imported) = Derivations::extract(
                &graph,
                &program.blocks,
                &program.records,
                &program.sites,
                &state.missing,
                &state.read_dependency,
                &roots,
            )
            .unwrap();
            assert_eq!(roots.len(), imported.len());
            for (index, derivation) in derivations.nodes.iter().enumerate() {
                assert!(
                    derivation
                        .premises
                        .iter()
                        .flatten()
                        .all(|premise| premise.0 < index)
                );
            }
            if let Some((origins, source)) = &source {
                let (raw, roots) =
                    lift(&graph, &program.blocks, origins, &derivations, &imported).unwrap();
                let (mut store, proofs) =
                    raw.lift_with(source, &roots, HashMap::default(), Default::default(), None);
                for proof in proofs {
                    store.check_proof(proof, source).unwrap();
                }
            }
        }
        let mut replay = EGraph::default();
        replay.parser.ensure_no_reserved_symbols = false;
        replay.parse_and_run_program(None, &emitted).unwrap();
        EGraph::default()
            .parse_and_run_program(None, &sanitized)
            .unwrap();
    }

    #[test]
    fn long_heads_share_read_dependencies() {
        let mut term = "(A)".to_owned();
        for _ in 0..40 {
            term = format!("(F {term})");
        }
        let mut graph = EGraph::new_with_proofs().with_proof_testing();
        graph
            .parse_and_run_program(
                None,
                &format!("(datatype E (A) (F E)) {term} (check {term})"),
            )
            .unwrap();
        let registry = graph.provenance_registry.as_ref().unwrap();
        assert!(registry.records.values().any(|record| record.read_chain));
        assert!(
            registry
                .records
                .values()
                .filter(|record| record.read_chain)
                .all(|record| record.dependencies < 16)
        );
    }

    #[test]
    fn records_datalog_derivations_and_function_merges() {
        let mut graph = EGraph::default();
        let commands = graph
            .parser
            .get_program_from_string(
                None,
                "(function edge (i64) i64 :merge (min old new))
             (function result (i64) i64 :no-merge)
             (set (edge 1) 2)
             (set (edge 1) 3)
             (function total (i64) i64 :merge (+ old new))
             (set (total 0) 2)
             (set (total 0) 3)
             (check (= 5 (total 0)))
             (rule ((= y (edge x))) ((set (result x) (+ y 1))))
             (run 1)
             (check (= 3 (result 1)))",
            )
            .unwrap();
        run(graph, commands, None);
    }

    #[test]
    fn instruments_an_independently_lowered_program() {
        let mut graph = EGraph::default();
        let commands = graph
            .parser
            .get_program_from_string(
                None,
                "(datatype E (A) (B) (F E) (G E E))
             (F (A)) (G (A) (A))
             (union (A) (B))
             (rewrite (F x) (G x x))
             (run 2)
             (check (= (F (B)) (G (A) (B))))",
            )
            .unwrap();
        let mut source = Vec::new();
        for command in commands {
            source.extend(graph.resolve_command_before_proofs(command).unwrap());
        }
        let source = proof_form(source, &mut graph.parser.symbol_gen);
        let flat = flatten_program(source.clone());
        let mut state = CongruenceState::new(&mut graph.parser.symbol_gen);
        let program =
            CongruencePass::lower(&mut graph.parser, &graph.type_info, &mut state, flat).unwrap();
        let mut target = EGraph::default();
        target.parser.symbol_gen = graph.parser.symbol_gen.clone();
        let (commands, origins) = program
            .commands
            .into_iter()
            .map(|item| (item.command, item.origin))
            .unzip();
        run(target, commands, Some((origins, source)));
    }
}
