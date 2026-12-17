//! A query fact in flat form: the facts lowering emits and proof lifting
//! reads, in one order.

use crate::ast::{ResolvedExpr, ResolvedExprExt, ResolvedFact, ResolvedVar};

/// A fact with every call bound to its own variable and applied to variables
/// and literals.
pub(crate) struct FlatFact {
    /// Each call of the source fact with the variable it is bound to. A call
    /// follows the calls among its arguments, and the left side's calls
    /// precede the right side's.
    pub calls: Vec<(ResolvedVar, ResolvedExpr)>,
    /// The source fact with each side that is a call replaced by the call's
    /// variable.
    pub fact: ResolvedFact,
}

impl FlatFact {
    /// Flatten `fact`. `fresh` must return a distinct, unused name on each
    /// call.
    pub(crate) fn new(fact: &ResolvedFact, fresh: &mut dyn FnMut() -> String) -> Self {
        let mut calls = Vec::new();
        let fact = match fact {
            ResolvedFact::Eq(span, lhs, rhs) => {
                let lhs = operand(lhs, fresh, &mut calls);
                let rhs = operand(rhs, fresh, &mut calls);
                ResolvedFact::Eq(span.clone(), lhs, rhs)
            }
            ResolvedFact::Fact(expr) => ResolvedFact::Fact(operand(expr, fresh, &mut calls)),
        };
        Self { calls, fact }
    }

    /// The call `operand` is bound to in this fact, if it is.
    pub(crate) fn call(&self, operand: &ResolvedExpr) -> Option<&ResolvedExpr> {
        let ResolvedExpr::Var(_, operand) = operand else {
            return None;
        };
        let mut calls = self.calls.iter();
        calls
            .find(|(var, _)| var.name == operand.name)
            .map(|(_, call)| call)
    }

    /// What this fact equates `var` with, if `var` is one of its sides.
    pub(crate) fn equated(&self, var: &ResolvedVar) -> Option<&ResolvedExpr> {
        let ResolvedFact::Eq(_, lhs, rhs) = &self.fact else {
            return None;
        };
        let named = |side: &ResolvedExpr| match side {
            ResolvedExpr::Var(_, side) => side.name == var.name,
            _ => false,
        };
        if named(lhs) {
            Some(rhs)
        } else if named(rhs) {
            Some(lhs)
        } else {
            None
        }
    }
}

/// The variable or literal holding the value of `expr`. A call is bound
/// first.
fn operand(
    expr: &ResolvedExpr,
    fresh: &mut dyn FnMut() -> String,
    calls: &mut Vec<(ResolvedVar, ResolvedExpr)>,
) -> ResolvedExpr {
    let ResolvedExpr::Call(span, call, args) = expr else {
        return expr.clone();
    };
    let args = args.iter().map(|arg| operand(arg, fresh, calls)).collect();
    let var = ResolvedVar {
        name: fresh(),
        sort: expr.output_type(),
        is_global_ref: false,
    };
    let call = ResolvedExpr::Call(span.clone(), call.clone(), args);
    calls.push((var.clone(), call));
    ResolvedExpr::Var(span.clone(), var)
}
