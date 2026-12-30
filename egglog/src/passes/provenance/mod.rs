#![doc = include_str!("mod.md")]

#[cfg(test)]
mod container_tests;
pub(crate) mod extraction;
pub(crate) mod registry;

use crate::ast::{
    Action, Command, Expr, Fact, FunctionRole, GenericActions, GenericMerge, Literal, Parser,
    RuleEvalMode, Schema, TablePrimitives,
};
use crate::passes::flatten::flat::FlatFact;
use crate::span;
use crate::util::{FreshGen, HashMap, HashSet, SymbolGen};
use std::mem::take;

/// One table row an action list depends on, as its lowered code names it.
#[derive(Clone)]
pub(crate) struct Read {
    pub table: String,
    /// The row's columns for a query match, or its key for a lookup. Each is
    /// a variable or a literal.
    pub row: Vec<Expr>,
}

/// One write an action list makes.
#[derive(Clone)]
pub(crate) struct Write {
    pub table: String,
    /// How many lookups the actions make before this write.
    pub lookups: usize,
}

/// An action list whose firings are recorded: a rule's, a top-level command's,
/// or a merge function's.
///
/// A firing's row holds the values of `vars`, then the evidence of each of
/// `reads`, then `traces` read traces, then the firing's ID.
#[derive(Clone)]
pub(crate) struct ActionList {
    /// The rows a firing depends on: the query's matches, then the lookups
    /// its actions make.
    pub reads: Vec<Read>,
    /// How many of `reads` are query matches.
    pub matches: usize,
    /// The query variables whose values a firing records.
    pub vars: Vec<String>,
    pub traces: usize,
    pub writes: Vec<Write>,
    /// The relation holding the list's firings, if it writes any row.
    pub relation: Option<String>,
}

pub(crate) struct RecordedProgram {
    pub commands: Vec<Command>,
    /// The recorded action lists in the order they were numbered, each with
    /// the index of the input command it belongs to.
    pub lists: Vec<(usize, ActionList)>,
    /// For each write in the order they were numbered, its action list's
    /// number and its position among that list's writes. A row's evidence
    /// holds twice its write's number, plus one for a swapped write.
    pub writes: Vec<(usize, usize)>,
}

/// A recorded table.
#[derive(Clone)]
struct Table {
    /// The schema the table was declared with, before its evidence columns.
    schema: Schema,
    /// The primitive reading a row's value, for the tables that have one.
    root: Option<String>,
    /// The primitives reading the firing that wrote a row and which of the
    /// firing's writes it was.
    evidence: (String, String),
}

#[derive(Clone)]
pub(crate) struct ProvenanceState {
    pub sort: String,
    pub missing: String,
    trace_sort: String,
    trace_readers: HashMap<String, String>,
    tables: HashMap<String, Table>,
    indexes: HashMap<String, String>,
    /// The table each interning primitive writes.
    interners: HashMap<String, String>,
    /// The table each reading primitive reads.
    readers: HashMap<String, String>,
    /// Lookups that return their argument when the table has no row for it.
    canonicalizers: HashSet<String>,
    /// Sorts whose values are, or contain, table-assigned IDs.
    id_sorts: HashSet<String>,
    /// Firing relations by column sorts.
    schemas: HashMap<Vec<String>, String>,
    /// The primitive recording a firing in each firing relation.
    records: HashMap<String, String>,
    declared: bool,
    /// The numbers of the next action list and the next write.
    pub next_list: usize,
    pub next_write: usize,
    pub force_naive: bool,
}

impl ProvenanceState {
    pub(crate) fn new(sort: String, names: &mut SymbolGen) -> Self {
        Self {
            sort,
            missing: names.fresh("Missing"),
            trace_sort: names.fresh("ReadTrace"),
            trace_readers: HashMap::default(),
            tables: HashMap::default(),
            indexes: HashMap::default(),
            interners: HashMap::default(),
            readers: HashMap::default(),
            canonicalizers: HashSet::default(),
            id_sorts: HashSet::default(),
            schemas: HashMap::default(),
            records: HashMap::default(),
            declared: false,
            next_list: 0,
            next_write: 0,
            force_naive: false,
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum Atom {
    Variable(String),
    Literal(Literal),
}

/// A row's evidence: the firing that wrote it and which of its writes.
type Evidence = (Expr, Expr);

#[derive(Default)]
struct Context {
    /// The number of the action list being instrumented.
    list: usize,
    /// The variable holding this firing's ID.
    firing: String,
    vars: Vec<(String, String)>,
    premises: Vec<Evidence>,
    lookups: Vec<Evidence>,
    reads: Vec<Read>,
    traces: Vec<Expr>,
    writes: Vec<Write>,
    needs_read_context: bool,
    aliases: HashMap<String, Expr>,
    interns: HashMap<(String, Vec<Atom>), (Expr, Evidence)>,
    /// Whether an unconditional write stored this firing's ID.
    wrote: bool,
    /// For each conditional write, the firing ID its row ended up with.
    selected: Vec<Expr>,
}

struct Instrument<'a> {
    parser: &'a mut Parser,
    state: &'a mut ProvenanceState,
    declarations: Vec<Command>,
    lists: Vec<(usize, ActionList)>,
    writes: Vec<(usize, usize)>,
}

pub(crate) fn instrument(
    program: Vec<Command>,
    parser: &mut Parser,
    state: &mut ProvenanceState,
) -> RecordedProgram {
    let mut pass = Instrument {
        parser,
        state,
        declarations: Vec::new(),
        lists: Vec::new(),
        writes: Vec::new(),
    };
    let mut commands = Vec::new();
    if !pass.state.declared {
        let sort = pass.state.sort.clone();
        let missing = pass.state.missing.clone();
        let trace_sort = pass.state.trace_sort.clone();
        let evidence = pass.parser.symbol_gen.fresh("Evidence");
        commands.extend(pass.parse(&format!(
            "(sort {sort}) (constructor {missing} () {sort} :internal-hidden)
             (sort {evidence} (Pair {sort} i64)) (sort {trace_sort} (Vec {evidence}))"
        )));
        pass.state.id_sorts.insert(sort);
        pass.state.id_sorts.insert(trace_sort);
        pass.state.declared = true;
    }
    for (index, source) in program.into_iter().enumerate() {
        let command = pass.command(source, index);
        commands.append(&mut pass.declarations);
        commands.push(command);
    }
    RecordedProgram {
        commands,
        lists: pass.lists,
        writes: pass.writes,
    }
}

fn variable(name: impl Into<String>) -> Expr {
    Expr::Var(span!(), name.into())
}
fn call(name: impl Into<String>, args: Vec<Expr>) -> Expr {
    Expr::Call(span!(), name.into(), args)
}
fn int(value: i64) -> Expr {
    Expr::Lit(span!(), Literal::Int(value))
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
/// The two operands when `key` and `value` order the same pair.
fn ordered_pair<'a>(key: &'a [Expr], value: &Expr) -> Option<(&'a Expr, &'a Expr)> {
    let [Expr::Call(_, max, operands)] = key else {
        return None;
    };
    let Expr::Call(_, min, others) = value else {
        return None;
    };
    let [first, second] = operands.as_slice() else {
        return None;
    };
    let same = |a: &[Expr], b: &[Expr]| {
        a.iter()
            .map(Expr::to_string)
            .eq(b.iter().map(Expr::to_string))
    };
    (max == "ordering-max" && min == "ordering-min" && same(operands, others))
        .then_some((first, second))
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

    /// Start instrumenting the next action list.
    fn context(&mut self) -> Context {
        let list = self.state.next_list;
        self.state.next_list += 1;
        Context {
            list,
            firing: self.parser.symbol_gen.fresh("firing"),
            ..Default::default()
        }
    }

    /// Bind the evidence of each row the flat `facts` match, and note the
    /// variables holding plain data.
    fn query(&mut self, facts: &mut Vec<Fact>, context: &mut Context) {
        let mut trace_facts = Vec::new();
        for fact in facts.iter_mut() {
            let state = &self.state;
            let reads = |head: &String| {
                state.tables.contains_key(head)
                    || state.indexes.contains_key(head)
                    || state.trace_readers.contains_key(head)
            };
            let FlatFact::Read { head, args, output } = FlatFact::new(fact, reads) else {
                continue;
            };
            let (head, mut args, output) = (head.clone(), args.to_vec(), output.cloned());
            let span = match fact {
                Fact::Eq(span, ..) => span.clone(),
                Fact::Fact(expr) => expr.span(),
            };
            if let Some(reader) = self.state.trace_readers.get(&head).cloned() {
                let trace = variable(self.fresh());
                trace_facts.push(Fact::Eq(span!(), trace.clone(), call(reader, args.clone())));
                context.traces.push(trace);
            }
            if let Some(table) = self.state.tables.get(&head) {
                // Outputs the query did not name are bound here, and not
                // recorded.
                let unnamed = match output {
                    Some(_) => 0,
                    None => table.schema.outputs.len(),
                };
                let unnamed: Vec<_> = (0..unnamed).map(|_| self.fresh()).collect();
                let named = output.map(fields);
                let mut values =
                    named.unwrap_or_else(|| unnamed.iter().cloned().map(variable).collect());
                let evidence = (variable(self.fresh()), variable(self.fresh()));
                let row: Vec<_> = args.iter().chain(&values).cloned().collect();
                values.extend([evidence.0.clone(), evidence.1.clone()]);
                *fact = Fact::Eq(span, tuple(values), call(head.clone(), args));
                self.matched(head, row, &unnamed, evidence, context);
            } else if let Some(table) = self.state.indexes.get(&head).cloned() {
                let evidence = (variable(self.fresh()), variable(self.fresh()));
                let row = args[1..].to_vec();
                args.extend([evidence.0.clone(), evidence.1.clone()]);
                *fact = Fact::Fact(call(head, args));
                self.matched(table, row, &[], evidence, context);
            }
        }
        facts.extend(trace_facts);
    }

    fn matched(
        &mut self,
        table: String,
        row: Vec<Expr>,
        unnamed: &[String],
        evidence: Evidence,
        context: &mut Context,
    ) {
        let schema = &self.state.tables[&table].schema;
        for (column, sort) in row.iter().zip(schema.input.iter().chain(&schema.outputs)) {
            if let Expr::Var(_, name) = column
                && !self.state.id_sorts.contains(sort)
                && !unnamed.contains(name)
                && context.vars.iter().all(|(seen, _)| seen != name)
            {
                context.vars.push((name.clone(), sort.clone()));
            }
        }
        context.premises.push(evidence);
        context.reads.push(Read { table, row });
    }

    fn relation(&mut self, context: &Context) -> String {
        let sort = self.state.sort.clone();
        let mut input: Vec<_> = context.vars.iter().map(|(_, sort)| sort.clone()).collect();
        for _ in 0..context.premises.len() + context.lookups.len() {
            input.extend([sort.clone(), "i64".to_owned()]);
        }
        input.extend(context.traces.iter().map(|_| self.state.trace_sort.clone()));
        input.push(sort);
        if let Some(name) = self.state.schemas.get(&input) {
            return name.clone();
        }
        let name = self.parser.symbol_gen.fresh("Fired");
        let record = self.parser.symbol_gen.fresh("record");
        self.state.records.insert(name.clone(), record.clone());
        self.declarations.push(Command::Function {
            span: span!(),
            name: name.clone(),
            schema: Schema {
                input: input.clone(),
                outputs: vec!["Unit".into()],
            },
            merge: None,
            hidden: true,
            role: FunctionRole::TermNode,
            unextractable: false,
            identity_vals: None,
            primitives: TablePrimitives {
                record: Some(record),
                ..TablePrimitives::default()
            },
            cost: None,
        });
        self.state.schemas.insert(input, name.clone());
        name
    }

    /// Number the next write of `table` and return the index its rows carry.
    fn write(&mut self, table: &str, context: &mut Context) -> i64 {
        let number = self.state.next_write;
        self.state.next_write += 1;
        self.writes.push((context.list, context.writes.len()));
        context.writes.push(Write {
            table: table.to_owned(),
            lookups: context.lookups.len(),
        });
        2 * number as i64
    }

    fn lookup(&mut self, table: String, key: Vec<Expr>, evidence: Evidence, context: &mut Context) {
        context.lookups.push(evidence);
        context.reads.push(Read { table, row: key });
    }

    /// The evidence of the row `table` holds for `key`, or `fallback`.
    fn evidence_of(
        &mut self,
        table: &str,
        key: &[Expr],
        fallback: Evidence,
        out: &mut Vec<Action>,
    ) -> Evidence {
        let mut read = |primitive: String, fallback: Expr, pass: &mut Self| {
            let name = pass.fresh();
            let mut args = key.to_vec();
            args.push(fallback);
            out.push(Action::Let(span!(), name.clone(), call(primitive, args)));
            variable(name)
        };
        let (proof, index) = self.state.tables[table].evidence.clone();
        (read(proof, fallback.0, self), read(index, fallback.1, self))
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
        if let Some(table) = self.state.interners.get(&name).cloned() {
            let index = int(self.write(&table, context));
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
                self.lookup(table, args, evidence, context);
                return value;
            }
            let own = (variable(context.firing.clone()), index);
            let mut inputs = args.clone();
            inputs.extend([own.0.clone(), own.1.clone()]);
            let value = self.fresh();
            out.push(Action::Let(
                span.clone(),
                value.clone(),
                Expr::Call(span.clone(), name, inputs),
            ));
            let observed = self.evidence_of(&table, &args, own, out);
            context.selected.push(observed.0.clone());
            self.lookup(table, args, observed.clone(), context);
            if let Some(key) = key {
                context
                    .interns
                    .insert(key, (variable(value.clone()), observed));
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
        let table = if direct_read {
            Some(name.clone())
        } else {
            self.state.readers.get(&name).cloned()
        };
        let Some(table) = table else {
            return Expr::Call(span, name, args);
        };
        let canonicalizer = self.state.canonicalizers.contains(&name);
        context.needs_read_context |= !canonicalizer;
        let key = args[..self.state.tables[&table].schema.input.len()].to_vec();
        let evidence = self.evidence_of(&table, &key, (self.absent(), int(0)), out);
        let value = Expr::Call(
            span.clone(),
            if direct_read {
                let root = &self.state.tables[&table].root;
                root.clone()
                    .expect("a table read in an action has a reader")
            } else {
                name.clone()
            },
            args,
        );
        if !canonicalizer {
            self.lookup(table, key, evidence, context);
            return value;
        }
        // An unchanged value did not depend on the row found for it.
        let result = self.fresh();
        out.push(Action::Let(span, result.clone(), value));
        let changed = self.fresh();
        out.push(Action::Let(
            span!(),
            changed.clone(),
            call(
                "select-eq",
                vec![
                    variable(result.clone()),
                    key[0].clone(),
                    self.absent(),
                    evidence.0,
                ],
            ),
        ));
        self.lookup(table, key, (variable(changed), evidence.1), context);
        variable(result)
    }

    /// Instrument the actions of one firing. The result still needs
    /// [`Self::finish`].
    fn actions(&mut self, actions: Vec<Action>, context: &mut Context) -> Vec<Action> {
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
                    let mut args: Vec<_> = args
                        .into_iter()
                        .map(|arg| self.expression(arg, context, &mut out))
                        .collect();
                    let value = self.expression(value, context, &mut out);
                    if self.state.tables.contains_key(&table) {
                        let index = self.write(&table, context);
                        // The write's index also says which operand was larger.
                        let index = if let Some((first, _)) = ordered_pair(&args, &value) {
                            let first = first.clone();
                            let larger = self.fresh();
                            out.push(Action::Let(span!(), larger.clone(), args.pop().unwrap()));
                            args.push(variable(larger.clone()));
                            call(
                                "select-eq",
                                vec![variable(larger), first, int(index), int(index + 1)],
                            )
                        } else {
                            int(index)
                        };
                        let mut values = fields(value);
                        values.extend([variable(context.firing.clone()), index]);
                        context.wrote = true;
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

    /// Allocate the firing's ID before `actions` and record the firing after
    /// them, unless none of its writes could have been kept.
    fn finish(
        &mut self,
        mut actions: Vec<Action>,
        context: Context,
        command: usize,
    ) -> Vec<Action> {
        let mut relation = None;
        if !context.writes.is_empty() {
            let relation = relation.insert(self.relation(&context)).clone();
            let firing = variable(context.firing.clone());
            let mut row: Vec<_> = context
                .vars
                .iter()
                .map(|(name, _)| variable(name.clone()))
                .collect();
            for (firing, index) in context.premises.iter().chain(&context.lookups) {
                row.extend([firing.clone(), index.clone()]);
            }
            row.extend(context.traces.iter().cloned());
            if context.wrote {
                row.push(firing);
                actions.push(Action::Set(
                    span!(),
                    relation,
                    row,
                    Expr::Lit(span!(), Literal::Unit),
                ));
            } else if !context.selected.is_empty() {
                // This firing's ID if any conditional write kept it.
                let mut kept = self.absent();
                for selected in &context.selected {
                    let next = self.fresh();
                    actions.push(Action::Let(
                        span!(),
                        next.clone(),
                        call(
                            "select-eq",
                            vec![selected.clone(), firing.clone(), firing.clone(), kept],
                        ),
                    ));
                    kept = variable(next);
                }
                let mut args = vec![firing.clone(), kept];
                args.extend(row);
                actions.push(Action::Let(
                    span!(),
                    self.fresh(),
                    call(self.state.records[&relation].clone(), args),
                ));
            }
            actions.insert(
                0,
                Action::Let(
                    span!(),
                    context.firing.clone(),
                    call(
                        "get-fresh!",
                        vec![Expr::Lit(span!(), Literal::String(self.state.sort.clone()))],
                    ),
                ),
            );
        }
        debug_assert_eq!(context.list + 1, self.state.next_list);
        self.lists.push((
            command,
            ActionList {
                matches: context.premises.len(),
                reads: context.reads,
                vars: context.vars.into_iter().map(|(name, _)| name).collect(),
                traces: context.traces.len(),
                writes: context.writes,
                relation,
            },
        ));
        actions
    }

    /// Instrument the merge of `name`, which had `noutputs` outputs before its
    /// evidence columns were added.
    fn merge(
        &mut self,
        name: &str,
        noutputs: usize,
        merge: &mut GenericMerge<String, String>,
        command: usize,
    ) {
        let mut context = self.context();
        let evidence = |row: &str| -> Evidence {
            (
                variable(format!("{row}{noutputs}")),
                variable(format!("{row}{}", noutputs + 1)),
            )
        };
        let (old, new) = (evidence("old"), evidence("new"));
        for row in [&old, &new] {
            context.premises.push(row.clone());
            context.reads.push(Read {
                table: name.to_owned(),
                row: Vec::new(),
            });
        }
        let rename = |name: String| match name.as_str() {
            "old" if noutputs == 1 => "old0".to_owned(),
            "new" if noutputs == 1 => "new0".to_owned(),
            _ => name,
        };
        let mut actions = self.actions(
            take(&mut merge.actions.0)
                .into_iter()
                .map(|action| action.map_symbols(&mut |name| name, &mut |name| rename(name)))
                .collect(),
            &mut context,
        );
        let result = merge
            .result
            .clone()
            .map_symbols(&mut |name| name, &mut |name| rename(name));
        let result = self.expression(result, &mut context, &mut actions);
        let mut outputs = fields(result);
        // A result equal to one of the colliding rows keeps that row's
        // evidence, so deriving a row again does not change it.
        let kept = match outputs.as_slice() {
            [Expr::Var(_, name)] if name == "old0" => old,
            [Expr::Var(_, name)] if name == "new0" => new,
            [Expr::Call(_, name, args)]
                if matches!(name.as_str(), "ordering-min" | "ordering-max")
                    && matches!(args.as_slice(), [Expr::Var(_, left), Expr::Var(_, right)]
                        if (left == "old0" && right == "new0") || (left == "new0" && right == "old0")) =>
            {
                let select = |old: Expr, new: Expr| {
                    call(
                        "select-eq",
                        vec![outputs[0].clone(), variable("old0"), old, new],
                    )
                };
                (select(old.0, new.0), select(old.1, new.1))
            }
            _ => {
                // Either row's evidence when every output equals that row's.
                let either = |old: Expr, new: Expr, neither: Expr| {
                    let mut kept = neither;
                    for (row, evidence) in [("new", new), ("old", old)] {
                        let mut selected = evidence;
                        for (column, value) in outputs.iter().enumerate().rev() {
                            selected = call(
                                "select-eq",
                                vec![
                                    value.clone(),
                                    variable(format!("{row}{column}")),
                                    selected,
                                    kept.clone(),
                                ],
                            );
                        }
                        kept = selected;
                    }
                    kept
                };
                let firing = self.fresh();
                actions.push(Action::Let(
                    span!(),
                    firing.clone(),
                    either(old.0, new.0, self.absent()),
                ));
                let index = self.fresh();
                actions.push(Action::Let(
                    span!(),
                    index.clone(),
                    either(old.1, new.1, int(0)),
                ));
                // Otherwise the row is this firing's own write.
                let own = int(self.write(name, &mut context));
                let otherwise = |own: Expr, kept: String, pass: &Self| {
                    call(
                        "select-eq",
                        vec![variable(firing.clone()), pass.absent(), own, variable(kept)],
                    )
                };
                let selected = self.fresh();
                actions.push(Action::Let(
                    span!(),
                    selected.clone(),
                    otherwise(variable(context.firing.clone()), firing.clone(), self),
                ));
                context.selected.push(variable(selected.clone()));
                (variable(selected), otherwise(own, index, self))
            }
        };
        outputs.extend([kept.0, kept.1]);
        let actions = self.finish(actions, context, command);
        *merge = GenericMerge {
            actions: GenericActions(actions),
            result: tuple(outputs),
        };
    }

    fn command(&mut self, mut command: Command, index: usize) -> Command {
        match &mut command {
            Command::Sort {
                name,
                presort_and_args,
                uf,
                primitives,
                ..
            } => {
                if uf.is_some() {
                    self.state.id_sorts.insert(name.clone());
                }
                if let Some(primitives) = primitives {
                    let trace = self.parser.symbol_gen.fresh("read_trace");
                    self.state
                        .trace_readers
                        .insert(primitives.rebuild.clone(), trace.clone());
                    primitives.reads = Some((trace, self.state.trace_sort.clone()));
                }
                fn mentions(expr: &Expr, sorts: &HashSet<String>) -> bool {
                    match expr {
                        Expr::Var(_, name) => sorts.contains(name),
                        Expr::Call(_, head, args) => {
                            sorts.contains(head) || args.iter().any(|arg| mentions(arg, sorts))
                        }
                        Expr::Lit(..) => false,
                    }
                }
                if let Some((_, args)) = presort_and_args
                    && args.iter().any(|arg| mentions(arg, &self.state.id_sorts))
                {
                    self.state.id_sorts.insert(name.clone());
                }
            }
            Command::Function {
                name,
                schema,
                merge,
                role,
                identity_vals,
                primitives,
                ..
            } => {
                if let Some(intern) = &primitives.intern {
                    self.state.interners.insert(intern.clone(), name.clone());
                }
                // Reading a constructor's view by its key would add the row.
                if primitives.root.is_none() && (!role.is_constructor_view() || role.is_global()) {
                    primitives.root = Some(self.parser.symbol_gen.fresh("root"));
                }
                if let Some(root) = &primitives.root {
                    self.state.readers.insert(root.clone(), name.clone());
                }
                if let Some(canon) = &primitives.canon {
                    self.state.readers.insert(canon.clone(), name.clone());
                    self.state.canonicalizers.insert(canon.clone());
                }
                let evidence = (
                    self.parser.symbol_gen.fresh("firing_of"),
                    self.parser.symbol_gen.fresh("write_of"),
                );
                primitives.evidence = Some(evidence.clone());
                let table = Table {
                    schema: schema.clone(),
                    root: primitives.root.clone(),
                    evidence,
                };
                self.state.tables.insert(name.clone(), table);
                let noutputs = schema.outputs.len();
                schema
                    .outputs
                    .extend([self.state.sort.clone(), "i64".to_owned()]);
                *identity_vals = Some(noutputs);
                if let Some(merge) = merge {
                    self.merge(name, noutputs, merge, index);
                }
            }
            Command::Index { name, function, .. } => {
                self.state.indexes.insert(name.clone(), function.clone());
            }
            Command::Rule { rule } => {
                let mut context = self.context();
                self.query(&mut rule.body, &mut context);
                let actions = self.actions(take(&mut rule.head.0), &mut context);
                let reads = context.needs_read_context || !context.traces.is_empty();
                rule.head.0 = self.finish(actions, context, index);
                if !rule.eval_mode.is_naive() {
                    if self.state.force_naive {
                        rule.eval_mode = RuleEvalMode::Naive;
                    } else if reads {
                        rule.eval_mode = RuleEvalMode::UnsafeSeminaive;
                    }
                }
            }
            Command::Actions(actions) => {
                let mut context = self.context();
                // A command fires once, so skipping its record saves nothing.
                context.wrote = true;
                let instrumented = self.actions(take(&mut actions.0), &mut context);
                actions.0 = self.finish(instrumented, context, index);
            }
            Command::Action(action) => {
                if let Action::Let(span, name, expr) = action {
                    let mut context = self.context();
                    context.wrote = true;
                    let mut actions = Vec::new();
                    let value = self.expression(expr.clone(), &mut context, &mut actions);
                    let mut actions = self.finish(actions, context, index);
                    actions.push(Action::Expr(span.clone(), value));
                    return Command::LetBegin(span.clone(), name.clone(), GenericActions(actions));
                }
                return self.command(
                    Command::Actions(GenericActions(vec![action.clone()])),
                    index,
                );
            }
            Command::Check(_, facts) => {
                self.query(facts, &mut Context::default());
            }
            Command::RunSchedule(schedule) => {
                *schedule = schedule.clone().visit_queries(&mut |mut facts| {
                    self.query(&mut facts, &mut Context::default());
                    facts
                });
            }
            Command::Fail(_, nested) => {
                *nested = nested
                    .drain(..)
                    .flat_map(|command| match self.command(command, index) {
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
        command
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::EGraph;
    use crate::TermDag;
    use crate::ast::{ResolvedNCommand, sanitize_internal_names};
    use crate::passes::congruence::lifting::lift;
    use crate::passes::congruence::{CongruencePass, CongruenceState, Origin};
    use crate::passes::provenance::extraction::Derivations;
    use crate::passes::{Lowered, lower};
    use crate::proofs::proof_builder::ProofBuilder;
    use crate::proofs::proof_format::ProofStore;
    use crate::proofs::proof_normal_form::proof_form;

    fn run(
        mut graph: EGraph,
        program: Vec<Command>,
        source: Option<(Vec<Option<Origin>>, Vec<ResolvedNCommand>)>,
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
        let mut state = ProvenanceState::new(
            graph.proof_state.proof_datatype.clone(),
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
        let (commands, lists): (Vec<_>, Vec<_>) = program.lists.into_iter().unzip();
        for name in ordinary_tables {
            assert!(!graph.functions[&name].can_subsume());
        }
        for function in graph.functions.values().filter(|function| {
            function.func_type.outputs.len() == 3
                && function.func_type.outputs[1].name() == state.sort
        }) {
            let mut roots = Vec::new();
            graph.backend.for_each(function.backend_id, |row| {
                let evidence = function.func_type.input.len() + 1;
                roots.push((row.vals[evidence], row.vals[evidence + 1]));
            });
            let (derivations, imported) =
                Derivations::extract(&graph, &lists, &program.writes, &state.missing, &roots)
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
                let origins: Vec<_> = commands
                    .iter()
                    .map(|command| origins[*command].clone())
                    .collect();
                let store =
                    ProofStore::new(TermDag::default(), HashMap::default(), Default::default());
                let mut proofs = ProofBuilder::new(store);
                let lowered = Lowered::new(source);
                let lifted = lift(
                    &graph,
                    &lowered,
                    &lists,
                    &origins,
                    &derivations,
                    &mut proofs,
                )
                .unwrap();
                lowered.lift(&mut proofs);
                for root in &imported {
                    proofs.store.check_proof(lifted[root.0], source).unwrap();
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
    fn a_long_head_records_one_firing() {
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
        let list = registry
            .lists
            .iter()
            .find(|list| list.reads.len() - list.matches == 41)
            .expect("the firing records each term it interned");
        let relation = list.relation.as_ref().unwrap();
        let mut firings = 0;
        graph
            .backend
            .for_each(graph.functions[relation].backend_id, |_| firings += 1);
        assert_eq!((list.matches, firings), (0, 1));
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
        let flat = lower(
            source.clone(),
            &mut graph.parser.symbol_gen,
            &mut graph.type_info.global_tables,
        );
        let mut state = CongruenceState::new(&mut graph.parser.symbol_gen);
        let program =
            CongruencePass::lower(&mut graph.parser, &graph.type_info, &mut state, flat, 0);
        let mut target = EGraph::default();
        target.parser.symbol_gen = graph.parser.symbol_gen.clone();
        let (commands, origins) = program
            .into_iter()
            .map(|item| (item.command, item.origin))
            .unzip();
        run(target, commands, Some((origins, source)));
    }
}
