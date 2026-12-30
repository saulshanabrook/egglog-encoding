//! Lift proofs about a program whose globals are table rows to the program
//! that binds them.
//!
//! [Global lowering](crate::ast::remove_globals) starts a rule's query with
//! one fact for each global the rule mentions, binding a variable to the
//! global's row. The proofs to lift state every rule step over the term each
//! global is defined as, so that variable stands for the same term the global
//! does, and a conclusion of the lowered rule is a conclusion of the rule as
//! written.

use crate::ast::{ResolvedExpr, ResolvedFact, ResolvedRule};
use crate::core::ResolvedCall;
use crate::proofs::proof_builder::ProofBuilder;
use crate::util::HashSet;
use std::rc::Rc;

/// The variable `fact` binds to a global's row, if it reads one.
pub(crate) fn read_variable(fact: &ResolvedFact) -> Option<&str> {
    let ResolvedFact::Eq(_, ResolvedExpr::Call(_, ResolvedCall::Func(table), _), output) = fact
    else {
        return None;
    };
    let ResolvedExpr::Var(_, variable) = output else {
        return None;
    };
    table.role.is_global().then_some(&variable.name)
}

/// Lift proofs about a program after global lowering to proofs about the
/// program before it. `before` gives that program's rule of a name.
///
/// On entry, every rule step in `proofs` has one premise for each fact of its
/// lowered rule, and binds the variable of each fact that reads a global to
/// the term the global is defined as. On return, each has one premise for
/// each fact the rule had before the pass and binds only that rule's
/// variables. Other steps and all conclusions are unchanged.
pub(crate) fn lift(before: &dyn Fn(&str) -> Rc<ResolvedRule>, proofs: &mut ProofBuilder) {
    proofs.rewrite_rule_steps(&mut |_, name, premises, substitution| {
        let rule = before(name);
        // The facts reading globals come first.
        let reads = premises.len() - rule.body.len();
        premises.drain(..reads);
        let mut own = HashSet::default();
        for fact in &rule.body {
            fact.visit_vars(&mut |_, variable| {
                own.insert(variable.name.clone());
            });
        }
        substitution.retain(|variable, _| own.contains(variable));
    });
}
