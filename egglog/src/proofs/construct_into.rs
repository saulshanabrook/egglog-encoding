#![doc = include_str!("construct_into.md")]

use super::flatten::flat::{FlatAction, reads_table};
use crate::ast::{
    FunctionSubtype, ResolvedAction, ResolvedActions, ResolvedExpr, ResolvedNCommand,
};
use crate::core::ResolvedCall;
use crate::util::HashMap;

/// Whether `head` is a constructor.
pub(crate) fn is_constructor(head: &ResolvedCall) -> bool {
    matches!(head, ResolvedCall::Func(function) if function.subtype == FunctionSubtype::Constructor)
}

/// Whether a constructor call can move from before `action` to after it
/// without changing what the action list does: `action` binds a variable to
/// a variable, a literal, or a call that reads or builds a row. A primitive
/// call is excluded because it can fail, which ends the action list.
fn passable(action: &ResolvedAction) -> bool {
    match action {
        ResolvedAction::Let(_, _, ResolvedExpr::Call(_, head, _)) => reads_table(head),
        ResolvedAction::Let(..) => true,
        _ => false,
    }
}

/// Each action the pass gives for the flat `actions`, with the index in
/// `actions` of the action it comes from. A `union` that the pass leaves
/// holding a call comes from the `let` that bound the call.
fn rewrite(actions: &[ResolvedAction]) -> Vec<(ResolvedAction, usize)> {
    // How many times the actions read each variable.
    let mut uses: HashMap<&str, usize> = HashMap::default();
    // The index of each `let` of a constructor call, by its variable.
    let mut built: HashMap<&str, usize> = HashMap::default();
    for (index, action) in actions.iter().enumerate() {
        if let ResolvedAction::Let(_, var, ResolvedExpr::Call(_, head, _)) = action
            && is_constructor(head)
        {
            built.insert(&var.name, index);
        }
        let operands: Vec<&ResolvedExpr> = match FlatAction::new(action) {
            FlatAction::Call { args, .. } | FlatAction::Change { args, .. } => {
                args.iter().collect()
            }
            FlatAction::Alias { value, .. } | FlatAction::Value(value) => vec![value],
            FlatAction::Set { args, value, .. } => args.iter().chain([value]).collect(),
            FlatAction::Union(lhs, rhs) => vec![lhs, rhs],
            FlatAction::Into { .. } => panic!("construct-into runs once"),
            FlatAction::Panic => vec![],
        };
        for operand in operands {
            if let ResolvedExpr::Var(_, var) = operand {
                *uses.entry(&var.name).or_default() += 1;
            }
        }
    }
    // The `let` whose call the `union` at each index takes, and whether that
    // call replaces the union's left operand.
    let mut guests: HashMap<usize, (usize, bool)> = HashMap::default();
    let mut dropped = vec![false; actions.len()];
    for (index, action) in actions.iter().enumerate() {
        let ResolvedAction::Union(_, ResolvedExpr::Var(_, lhs), ResolvedExpr::Var(_, rhs)) = action
        else {
            continue;
        };
        if lhs.name == rhs.name {
            dropped[index] = true;
            continue;
        }
        // A call moves to the union only past actions that write nothing
        // and cannot fail, and only if the union alone reads its value.
        let guest = |var: &str| {
            let bound = *built.get(var)?;
            let between = &actions[bound + 1..index];
            let movable = uses[var] == 1 && between.iter().all(passable);
            movable.then_some(bound)
        };
        let guest = match (guest(&lhs.name), guest(&rhs.name)) {
            (Some(lhs), Some(rhs)) if lhs > rhs => (lhs, true),
            (_, Some(rhs)) => (rhs, false),
            (Some(lhs), None) => (lhs, true),
            (None, None) => continue,
        };
        dropped[guest.0] = true;
        guests.insert(index, guest);
    }
    let mut out = Vec::new();
    for (index, action) in actions.iter().enumerate() {
        if dropped[index] {
            continue;
        }
        let Some(&(guest, is_lhs)) = guests.get(&index) else {
            out.push((action.clone(), index));
            continue;
        };
        let ResolvedAction::Let(_, _, call) = &actions[guest] else {
            unreachable!()
        };
        let ResolvedAction::Union(span, lhs, rhs) = action else {
            unreachable!()
        };
        let (lhs, rhs) = if is_lhs { (call, rhs) } else { (lhs, call) };
        let union = ResolvedAction::Union(span.clone(), lhs.clone(), rhs.clone());
        out.push((union, guest));
    }
    out
}

/// The flat `actions` with each `union` holding the constructor call it can
/// build into its other operand, and for each resulting action the index in
/// `actions` of the action it comes from. A `union` holding a call comes
/// from the `let` that bound the call.
pub(crate) fn construct_into(actions: &ResolvedActions) -> (ResolvedActions, Vec<usize>) {
    let (actions, origins) = rewrite(&actions.0).into_iter().unzip();
    (ResolvedActions::new(actions), origins)
}

/// Apply [`construct_into`] to every action list of a flat program.
pub(crate) fn construct_into_program(program: Vec<ResolvedNCommand>) -> Vec<ResolvedNCommand> {
    program
        .into_iter()
        .map(|command| match command {
            ResolvedNCommand::NormRule { mut rule } => {
                rule.head = construct_into(&rule.head).0;
                ResolvedNCommand::NormRule { rule }
            }
            ResolvedNCommand::CoreActions(actions) => {
                ResolvedNCommand::CoreActions(construct_into(&actions).0)
            }
            ResolvedNCommand::Fail(span, commands) => {
                ResolvedNCommand::Fail(span, construct_into_program(commands))
            }
            other => other,
        })
        .collect()
}
