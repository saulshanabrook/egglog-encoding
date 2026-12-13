//! An action list in flat form: the steps lowering emits and proof lifting
//! replays, in one order.

use crate::ast::{FunctionSubtype, ResolvedAction, ResolvedExpr, ResolvedExprExt, ResolvedVar};
use crate::core::ResolvedCall;
use crate::typechecking::FuncType;
use crate::util::{HashMap, HashSet};

/// An action list with every call bound by its own `let` and applied to
/// variables and literals. An `Expr` action holds the variable or literal its
/// source expression evaluates to.
pub(crate) struct FlatHead {
    pub actions: Vec<ResolvedAction>,
    /// For each of `actions`, the index of the source action it comes from
    /// and the path of the expression it computes there: an operand index,
    /// then child indices. Only a `let` of a call has a path.
    pub sources: Vec<(usize, Vec<usize>)>,
    /// Guest variable to the e-class into which its constructor is built.
    pub construct_into: HashMap<String, ConstructInto>,
}

impl FlatHead {
    /// Flatten `actions`, building a `union`'s constructor operand into the
    /// other operand's e-class where [`plan_construct_into`] allows. `fresh`
    /// must return a distinct, unused name on each call.
    pub(crate) fn new(actions: &[ResolvedAction], fresh: &mut dyn FnMut() -> String) -> Self {
        let mut flattener = Flattener {
            fresh,
            steps: vec![],
            source: 0,
        };
        for (index, action) in actions.iter().enumerate() {
            flattener.source = index;
            flattener.action(action);
        }
        let (actions, sources): (Vec<_>, Vec<_>) = flattener.steps.into_iter().unzip();
        let (construct_into, dropped) = plan_construct_into(&actions);
        Self {
            actions: without(actions, &dropped),
            sources: without(sources, &dropped),
            construct_into,
        }
    }
}

/// `items` without those at the indices in `dropped`.
fn without<T>(items: Vec<T>, dropped: &HashSet<usize>) -> Vec<T> {
    let items = items.into_iter().enumerate();
    items
        .filter(|(index, _)| !dropped.contains(index))
        .map(|(_, item)| item)
        .collect()
}

struct Flattener<'a> {
    fresh: &'a mut dyn FnMut() -> String,
    /// The flat actions so far, each with its source.
    steps: Vec<(ResolvedAction, (usize, Vec<usize>))>,
    /// The index of the action being flattened.
    source: usize,
}

impl Flattener<'_> {
    fn push(&mut self, action: ResolvedAction, path: &[usize]) {
        self.steps.push((action, (self.source, path.to_vec())));
    }

    /// The variable or literal holding the value of `expr`, whose path is
    /// `path`. A call is bound first.
    fn operand(&mut self, expr: &ResolvedExpr, path: &mut Vec<usize>) -> ResolvedExpr {
        let ResolvedExpr::Call(span, call, args) = expr else {
            return expr.clone();
        };
        let args = self.args(args, path);
        let var = ResolvedVar {
            name: (self.fresh)(),
            sort: expr.output_type(),
            is_global_ref: false,
        };
        let call = ResolvedExpr::Call(span.clone(), call.clone(), args);
        self.push(ResolvedAction::Let(span.clone(), var.clone(), call), path);
        ResolvedExpr::Var(span.clone(), var)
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
            ResolvedAction::Let(span, var, ResolvedExpr::Call(call_span, call, args)) => {
                let mut path = vec![0];
                let args = self.args(args, &mut path);
                let call = ResolvedExpr::Call(call_span.clone(), call.clone(), args);
                self.push(ResolvedAction::Let(span.clone(), var.clone(), call), &path);
            }
            ResolvedAction::Let(..) | ResolvedAction::Panic(..) => self.push(action.clone(), &[]),
            ResolvedAction::Expr(span, expr) => {
                let value = self.operand(expr, &mut vec![0]);
                self.push(ResolvedAction::Expr(span.clone(), value), &[]);
            }
            ResolvedAction::Union(span, lhs, rhs) => {
                let mut operands = [lhs.clone(), rhs.clone()];
                // A function's value is available before either operand is
                // built. Bind it first, so that construct-into can build the
                // other operand into it.
                for reads in [true, false] {
                    for (index, operand) in operands.iter_mut().enumerate() {
                        if reads_function(operand) == reads {
                            *operand = self.operand(operand, &mut vec![index]);
                        }
                    }
                }
                let [lhs, rhs] = operands;
                self.push(ResolvedAction::Union(span.clone(), lhs, rhs), &[]);
            }
            ResolvedAction::Set(span, call, args, value) => {
                let operands = self.args(args, &mut vec![]);
                let value = self.operand(value, &mut vec![args.len()]);
                let set = ResolvedAction::Set(span.clone(), call.clone(), operands, value);
                self.push(set, &[]);
            }
            ResolvedAction::Change(span, change, call, args) => {
                let operands = self.args(args, &mut vec![]);
                let change = ResolvedAction::Change(span.clone(), *change, call.clone(), operands);
                self.push(change, &[]);
            }
        }
    }
}

/// Whether `expr` reads a custom function's value.
fn reads_function(expr: &ResolvedExpr) -> bool {
    matches!(expr, ResolvedExpr::Call(_, ResolvedCall::Func(function), _) if function.subtype == FunctionSubtype::Custom)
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

/// Where a construct-into guest's e-class comes from.
#[derive(Clone, Debug)]
pub(crate) struct ConstructInto {
    /// The variable holding the e-class the guest is built into.
    pub target: String,
    /// Whether the target was the dropped `union`'s left operand.
    pub target_is_lhs: bool,
}

/// Plan the construct-into optimization over flat actions. Returns a map from
/// each guest variable — whose constructor is built into the target's e-class
/// instead of a fresh one — to where that e-class comes from, and the set of
/// union action indices it makes redundant.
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
        let (ResolvedExpr::Var(_, va), ResolvedExpr::Var(_, vb)) = (lhs, rhs) else {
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
