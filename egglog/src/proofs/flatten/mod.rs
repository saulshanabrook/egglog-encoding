#![doc = include_str!("mod.md")]

pub(crate) mod flat;
mod lifting;

pub(crate) use lifting::lift;

use flat::reads_table;

use crate::ast::{
    ResolvedAction, ResolvedActions, ResolvedExpr, ResolvedExprExt, ResolvedFact, ResolvedMerge,
    ResolvedNCommand, ResolvedRule, ResolvedVar,
};
use crate::flatten::{PatternAtom, flatten_pattern};
use crate::util::{FreshGen, HashSet, INTERNAL_SYMBOL_PREFIX, SymbolGen};

/// Where a flat action comes from: the index of the action it was written
/// in, and the path there of the call it holds: an operand index, then child
/// indices. The path is empty for an action that holds no call.
pub(crate) type Source = (usize, Vec<usize>);

/// Whether `expr` reads a table.
fn reads(expr: &ResolvedExpr) -> bool {
    matches!(expr, ResolvedExpr::Call(_, head, _) if reads_table(head))
}

/// Whether flattening a query binds `child`, an argument of `parent`, to a
/// variable.
fn binds(parent: &ResolvedExpr, child: &ResolvedExpr) -> bool {
    matches!(child, ResolvedExpr::Call(..)) && (reads(parent) || reads(child))
}

/// Whether flattening binds the left side of an equality between `lhs` and
/// `rhs` to a variable.
fn binds_side(lhs: &ResolvedExpr, rhs: &ResolvedExpr) -> bool {
    let calls = matches!(lhs, ResolvedExpr::Call(..)) && matches!(rhs, ResolvedExpr::Call(..));
    calls && (reads(lhs) || reads(rhs))
}

/// Whether flattening leaves `fact` as it is.
fn is_flat(fact: &ResolvedFact) -> bool {
    let nested = |expr: &ResolvedExpr| match expr {
        ResolvedExpr::Call(_, _, args) => args.iter().any(|arg| binds(expr, arg)),
        _ => false,
    };
    match fact {
        ResolvedFact::Eq(_, lhs, rhs) => !nested(lhs) && !nested(rhs) && !binds_side(lhs, rhs),
        ResolvedFact::Fact(expr) => !nested(expr),
    }
}

/// A fresh variable for the value of `expr`.
fn variable(expr: &ResolvedExpr, names: &mut SymbolGen) -> ResolvedVar {
    ResolvedVar {
        name: names.fresh("v"),
        sort: expr.output_type(),
        is_global_ref: false,
    }
}

/// Flatten the arguments of `expr`, a side of a fact, into `facts`,
/// returning what remains in its place.
fn flatten_expr(
    expr: &ResolvedExpr,
    names: &mut SymbolGen,
    facts: &mut Vec<ResolvedFact>,
) -> ResolvedExpr {
    if !matches!(expr, ResolvedExpr::Call(..)) {
        return expr.clone();
    }
    let atoms = flatten_pattern(
        expr,
        None,
        &|expr| match expr {
            ResolvedExpr::Call(_, _, args) => args,
            _ => &[],
        },
        &|parent, _, child| binds(parent, child),
        &mut |expr| {
            let var = variable(expr, names);
            (Some(var.clone()), ResolvedExpr::Var(expr.span(), var))
        },
    );
    /// Emit the next atom after the atoms nested in it, which follow it.
    fn emit<'a>(
        atoms: &mut impl Iterator<Item = PatternAtom<'a, ResolvedExpr, Option<ResolvedVar>>>,
        facts: &mut Vec<ResolvedFact>,
    ) -> ResolvedExpr {
        let atom = atoms.next().expect("one atom per source application");
        for _ in &atom.children {
            emit(atoms, facts);
        }
        let ResolvedExpr::Call(span, head, _) = atom.source else {
            unreachable!()
        };
        let flat = ResolvedExpr::Call(span.clone(), head.clone(), atom.arguments);
        let Some(var) = atom.binding else {
            return flat;
        };
        let variable = ResolvedExpr::Var(span.clone(), var);
        facts.push(ResolvedFact::Eq(span.clone(), variable.clone(), flat));
        variable
    }
    emit(&mut atoms.into_iter(), facts)
}

fn flatten_query(facts: &[ResolvedFact], names: &mut SymbolGen) -> Vec<ResolvedFact> {
    let mut flat = Vec::new();
    for fact in facts {
        let fact = match fact {
            ResolvedFact::Eq(span, lhs, rhs) => {
                let mut lhs = flatten_expr(lhs, names, &mut flat);
                let rhs = flatten_expr(rhs, names, &mut flat);
                if binds_side(&lhs, &rhs) {
                    let var = ResolvedExpr::Var(lhs.span(), variable(&lhs, names));
                    flat.push(ResolvedFact::Eq(lhs.span(), var.clone(), lhs));
                    lhs = var;
                }
                ResolvedFact::Eq(span.clone(), lhs, rhs)
            }
            ResolvedFact::Fact(expr) => ResolvedFact::Fact(flatten_expr(expr, names, &mut flat)),
        };
        flat.push(fact);
    }
    flat
}

struct Actions<'a> {
    names: &'a mut SymbolGen,
    /// The flat actions so far, each with its source.
    flat: Vec<(ResolvedAction, Source)>,
    /// The index of the action being flattened.
    source: usize,
}

impl Actions<'_> {
    fn push(&mut self, action: ResolvedAction, path: &[usize]) {
        self.flat.push((action, (self.source, path.to_vec())));
    }

    /// `expr`, whose path is `path`, with each call among its arguments bound
    /// first.
    fn call(&mut self, expr: &ResolvedExpr, path: &mut Vec<usize>) -> ResolvedExpr {
        let ResolvedExpr::Call(span, head, args) = expr else {
            return expr.clone();
        };
        let args = self.args(args, path);
        ResolvedExpr::Call(span.clone(), head.clone(), args)
    }

    /// The variable or literal holding the value of `expr`, whose path is
    /// `path`. A call is bound first.
    fn operand(&mut self, expr: &ResolvedExpr, path: &mut Vec<usize>) -> ResolvedExpr {
        if !matches!(expr, ResolvedExpr::Call(..)) {
            return expr.clone();
        }
        let call = self.call(expr, path);
        let var = variable(expr, self.names);
        self.push(ResolvedAction::Let(expr.span(), var.clone(), call), path);
        ResolvedExpr::Var(expr.span(), var)
    }

    /// The operands of a call or action at `path`.
    fn args(&mut self, args: &[ResolvedExpr], path: &mut Vec<usize>) -> Vec<ResolvedExpr> {
        let mut operands = Vec::with_capacity(args.len());
        for (index, arg) in args.iter().enumerate() {
            path.push(index);
            operands.push(self.operand(arg, path));
            path.pop();
        }
        operands
    }

    fn action(&mut self, action: &ResolvedAction) {
        match action {
            ResolvedAction::Let(span, var, expr @ ResolvedExpr::Call(..)) => {
                let call = self.call(expr, &mut vec![0]);
                self.push(ResolvedAction::Let(span.clone(), var.clone(), call), &[0]);
            }
            ResolvedAction::Expr(span, expr @ ResolvedExpr::Call(..)) => {
                let call = self.call(expr, &mut vec![0]);
                self.push(ResolvedAction::Expr(span.clone(), call), &[0]);
            }
            ResolvedAction::Let(..) | ResolvedAction::Expr(..) | ResolvedAction::Panic(..) => {
                self.push(action.clone(), &[])
            }
            ResolvedAction::Union(span, lhs, rhs) => {
                let lhs = self.operand(lhs, &mut vec![0]);
                let rhs = self.operand(rhs, &mut vec![1]);
                self.push(ResolvedAction::Union(span.clone(), lhs, rhs), &[]);
            }
            ResolvedAction::Set(span, head, args, value) => {
                let operands = self.args(args, &mut vec![]);
                let value = self.operand(value, &mut vec![args.len()]);
                let set = ResolvedAction::Set(span.clone(), head.clone(), operands, value);
                self.push(set, &[]);
            }
            ResolvedAction::Change(span, change, head, args) => {
                let operands = self.args(args, &mut vec![]);
                let change = ResolvedAction::Change(span.clone(), *change, head.clone(), operands);
                self.push(change, &[]);
            }
        }
    }
}

fn flatten_actions(
    actions: &[ResolvedAction],
    names: &mut SymbolGen,
) -> (ResolvedActions, Vec<Source>) {
    let mut flattener = Actions {
        names,
        flat: Vec::new(),
        source: 0,
    };
    for (index, action) in actions.iter().enumerate() {
        flattener.source = index;
        flattener.action(action);
    }
    let (actions, sources) = flattener.flat.into_iter().unzip();
    (ResolvedActions::new(actions), sources)
}

/// A generator of variables that `facts` and `actions` do not mention.
fn fresh_names(facts: &[ResolvedFact], actions: &ResolvedActions) -> SymbolGen {
    let mut taken = HashSet::default();
    for fact in facts {
        fact.visit_vars(&mut |_, var| {
            taken.insert(var.name.clone());
        });
    }
    actions.visit_vars(&mut |_, var| {
        taken.insert(var.name.clone());
    });
    SymbolGen::apart_from(&format!("{INTERNAL_SYMBOL_PREFIX}flatten-"), &taken)
}

/// `rule` with its query and actions flat, and the source of each of its
/// flat actions.
pub(crate) fn flat_rule(rule: &ResolvedRule) -> (ResolvedRule, Vec<Source>) {
    let mut names = fresh_names(&rule.body, &rule.head);
    let body = flatten_query(&rule.body, &mut names);
    let (head, sources) = flatten_actions(&rule.head.0, &mut names);
    let rule = ResolvedRule {
        body,
        head,
        ..rule.clone()
    };
    (rule, sources)
}

/// `actions`, which no query precedes, in flat form, and the source of each
/// flat action.
pub(crate) fn flat_actions(actions: &ResolvedActions) -> (ResolvedActions, Vec<Source>) {
    flatten_actions(&actions.0, &mut fresh_names(&[], actions))
}

/// The flat actions computing `expr`, with their variables taken from
/// `names`. The last is an expression action holding the value: a variable,
/// a literal, or a call applied to variables and literals.
pub(crate) fn flat_value(expr: &ResolvedExpr, names: &mut SymbolGen) -> ResolvedActions {
    let value = ResolvedAction::Expr(expr.span(), expr.clone());
    flatten_actions(&[value], names).0
}

/// `merge` with its actions flat. Its result is a variable, a literal, or a
/// call applied to variables and literals.
pub(crate) fn flat_merge(merge: &ResolvedMerge) -> ResolvedMerge {
    let mut actions = merge.actions.clone();
    let span = merge.result.span();
    actions
        .0
        .push(ResolvedAction::Expr(span, merge.result.clone()));
    let (mut actions, _) = flat_actions(&actions);
    let Some(ResolvedAction::Expr(_, result)) = actions.0.pop() else {
        unreachable!("flattening keeps an expression action last")
    };
    ResolvedMerge { actions, result }
}

/// Flatten the queries, actions, and merge expressions of a resolved program
/// that is in proof normal form and has no global bindings. Every top-level
/// action becomes a block. The operands of an `extract` stay as written,
/// since the command holds no actions.
pub(crate) fn flatten_program(program: Vec<ResolvedNCommand>) -> Vec<ResolvedNCommand> {
    program
        .into_iter()
        .map(|command| match command {
            ResolvedNCommand::NormRule { rule } => ResolvedNCommand::NormRule {
                rule: flat_rule(&rule).0,
            },
            ResolvedNCommand::CoreAction(action) => {
                assert!(
                    !matches!(action, ResolvedAction::Let(..)),
                    "global bindings are lowered before flattening"
                );
                let actions = ResolvedActions::singleton(action);
                ResolvedNCommand::CoreActions(flat_actions(&actions).0)
            }
            ResolvedNCommand::CoreActions(actions) => {
                ResolvedNCommand::CoreActions(flat_actions(&actions).0)
            }
            ResolvedNCommand::Function(mut decl) => {
                decl.merge = decl.merge.as_ref().map(flat_merge);
                ResolvedNCommand::Function(decl)
            }
            ResolvedNCommand::Fail(span, commands) => {
                ResolvedNCommand::Fail(span, flatten_program(commands))
            }
            other => other.visit_queries(&mut |facts| {
                let mut names = fresh_names(&facts, &ResolvedActions::default());
                flatten_query(&facts, &mut names)
            }),
        })
        .collect()
}
