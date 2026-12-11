//! Normalize constructor operands and eliminate unions by constructing into their target.

use crate::ast::{
    FunctionSubtype, GenericExpr, ResolvedAction, ResolvedExpr, ResolvedExprExt, ResolvedVar,
};
use crate::core::ResolvedCall;
use crate::typechecking::FuncType;
use crate::util::{HashMap, HashSet};

/// An action block with constructor operands of unions bound to local variables.
pub(crate) struct ActionPlan {
    pub actions: Vec<ResolvedAction>,
    /// Guest variable to the e-class into which its constructor is built.
    pub construct_into: HashMap<String, ConstructInto>,
    /// Indices of unions made redundant by the plan.
    pub dropped: HashSet<usize>,
}

impl ActionPlan {
    /// Plan an action block. `fresh` must return a distinct, unused name on each call.
    pub(crate) fn new(actions: &[ResolvedAction], fresh: &mut dyn FnMut() -> String) -> Self {
        let actions = normalize_union_operands(actions, fresh);
        let (construct_into, dropped) = plan_construct_into(&actions);
        Self {
            actions,
            construct_into,
            dropped,
        }
    }
}

/// The `(FuncType, args)` of a constructor-application expression, else `None`.
pub(crate) fn constructor_operand(expr: &ResolvedExpr) -> Option<(&FuncType, &[ResolvedExpr])> {
    match expr {
        ResolvedExpr::Call(_, ResolvedCall::Func(func_type), args)
            if func_type.subtype == FunctionSubtype::Constructor =>
        {
            Some((func_type, args.as_slice()))
        }
        _ => None,
    }
}

/// Lift each constructor-application `union` operand into a preceding `let`, so
/// that every `union` operand [`plan_construct_into`] sees is a variable.
fn normalize_union_operands(
    actions: &[ResolvedAction],
    fresh: &mut dyn FnMut() -> String,
) -> Vec<ResolvedAction> {
    let mut out = vec![];
    for action in actions {
        visit_normalized_action(action, fresh, &mut |_, action| out.push(action));
    }
    out
}

/// Visit a normalized action and the original operand of each lifted `let`.
pub(crate) fn visit_normalized_action(
    action: &ResolvedAction,
    fresh: &mut dyn FnMut() -> String,
    emit: &mut impl FnMut(Option<usize>, ResolvedAction),
) {
    match action {
        ResolvedAction::Union(span, lhs, rhs) => {
            // A function's value is available before either operand is built.
            // Bind it first, so construct-into sees a variable target whether
            // the operand was written as a variable or as a read.
            let mut operands = [lhs.clone(), rhs.clone()];
            for (index, operand) in operands.iter_mut().enumerate() {
                if matches!(operand, ResolvedExpr::Call(_, ResolvedCall::Func(function), _) if function.subtype == FunctionSubtype::Custom)
                {
                    let var = ResolvedVar {
                        name: fresh(),
                        sort: operand.output_type(),
                        is_global_ref: false,
                    };
                    emit(
                        Some(index),
                        ResolvedAction::Let(span.clone(), var.clone(), operand.clone()),
                    );
                    *operand = ResolvedExpr::Var(span.clone(), var);
                }
            }
            let [lhs, rhs] = operands;
            let lhs = lift_union_operand(lhs, fresh, &mut |action| emit(Some(0), action));
            let rhs = lift_union_operand(rhs, fresh, &mut |action| emit(Some(1), action));
            emit(None, ResolvedAction::Union(span.clone(), lhs, rhs));
        }
        other => emit(None, other.clone()),
    }
}

/// If `operand` is a constructor application, emit a fresh `let` and return
/// a variable referencing it; otherwise return `operand`
/// unchanged.
fn lift_union_operand(
    operand: ResolvedExpr,
    fresh: &mut dyn FnMut() -> String,
    emit: &mut impl FnMut(ResolvedAction),
) -> ResolvedExpr {
    if constructor_operand(&operand).is_none() {
        return operand;
    }
    let span = operand.span();
    let var = ResolvedVar {
        name: fresh(),
        sort: operand.output_type(),
        is_global_ref: false,
    };
    emit(ResolvedAction::Let(span.clone(), var.clone(), operand));
    GenericExpr::Var(span, var)
}

/// Where a construct-into guest's e-class comes from.
#[derive(Clone, Debug)]
pub(crate) struct ConstructInto {
    /// The variable holding the e-class the guest is built into.
    pub target: String,
    /// Whether the target was the dropped `union`'s left operand.
    pub target_is_lhs: bool,
}

/// Plan the construct-into optimization over normalized actions (union operands
/// are variables). Returns a map from each guest variable — whose constructor is
/// built into the target's e-class instead of a fresh one — to where that e-class
/// comes from, and the set of union action indices it makes redundant.
///
/// Conservative: only a `union` of two distinct, not-yet-touched variables where
/// at least one is a constructor-`let` is optimized. The guest is the
/// later-defined constructor operand (so the target's e-class is already bound
/// where the guest is built); a matched (un-`let`) variable is always an eligible
/// target.
fn plan_construct_into(
    actions: &[ResolvedAction],
) -> (HashMap<String, ConstructInto>, HashSet<usize>) {
    let mut all_def: HashMap<String, usize> = HashMap::default();
    let mut ctor_def: HashMap<String, usize> = HashMap::default();
    for (i, action) in actions.iter().enumerate() {
        if let ResolvedAction::Let(_, v, expr) = action {
            all_def.insert(v.name.clone(), i);
            if constructor_operand(expr).is_some() {
                ctor_def.insert(v.name.clone(), i);
            }
        }
    }

    let mut construct_into: HashMap<String, ConstructInto> = HashMap::default();
    let mut dropped: HashSet<usize> = HashSet::default();
    let mut used: HashSet<String> = HashSet::default();
    for (i, action) in actions.iter().enumerate() {
        let ResolvedAction::Union(_, lhs, rhs) = action else {
            continue;
        };
        let (GenericExpr::Var(_, va), GenericExpr::Var(_, vb)) = (lhs, rhs) else {
            continue;
        };
        let (a, b) = (va.name.clone(), vb.name.clone());
        if a == b {
            // Union of a variable with itself is a no-op.
            dropped.insert(i);
            continue;
        }
        if used.contains(&a) || used.contains(&b) {
            // Keep chains of optimized unions out of scope for now.
            continue;
        }
        let (guest, target) = match (ctor_def.get(&a), ctor_def.get(&b)) {
            (Some(&ia), Some(&ib)) => {
                if ia >= ib {
                    (a.clone(), b)
                } else {
                    (b, a.clone())
                }
            }
            (Some(_), None) => (a.clone(), b),
            (None, Some(_)) => (b, a.clone()),
            (None, None) => continue,
        };
        // The target's e-class must be bound where the guest is built: a matched
        // variable always is; a `let` must precede the guest's.
        let guest_idx = ctor_def[&guest];
        if let Some(&target_idx) = all_def.get(&target)
            && target_idx >= guest_idx
        {
            continue;
        }
        used.insert(guest.clone());
        used.insert(target.clone());
        let target_is_lhs = target == a;
        construct_into.insert(
            guest,
            ConstructInto {
                target,
                target_is_lhs,
            },
        );
        dropped.insert(i);
    }
    (construct_into, dropped)
}
