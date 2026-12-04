//! Flatten proof-normalized queries and lift their premises back to that form.
//!
//! This pass does not implement proof normal form: that user-facing restriction
//! is applied first and remains the program against which certificates check.
//! Flattening only introduces local query bindings. Its lifter uses the retained
//! tree edges, independently of congruence maintenance and proof recording.

use crate::ResolvedCall;
use crate::ast::{
    ResolvedExpr, ResolvedExprExt, ResolvedFact, ResolvedNCommand, ResolvedRule, ResolvedVar,
};
use crate::flatten::flatten_pattern;
use crate::util::{FreshGen, HashSet, SymbolGen};

use super::congruence_lifting::ProofBuilder;
use super::proof_format::ProofId;
use super::proof_head::{ProofAlgebra, congr, sym};

#[derive(Clone, Default)]
struct Premise {
    left: Vec<(usize, usize)>,
    right: Vec<(usize, usize)>,
    custom: bool,
}

/// A flat query and its source-premise correspondence. Each binding precedes
/// its uses; the source roots preserve the original query's premise order.
pub(crate) struct FlatQuery {
    pub facts: Vec<ResolvedFact>,
    premises: Vec<Premise>,
    roots: Vec<usize>,
}

impl FlatQuery {
    pub(crate) fn for_rule(rule: &ResolvedRule) -> Self {
        let mut reserved = HashSet::default();
        rule.head.visit_vars(&mut |_, var| {
            reserved.insert(var.name.clone());
        });
        Self::new(&rule.body, reserved)
    }

    fn new(facts: &[ResolvedFact], mut reserved: HashSet<String>) -> Self {
        for fact in facts {
            match fact {
                ResolvedFact::Eq(_, a, b) => {
                    reserved.extend(a.vars().chain(b.vars()).map(|v| v.name));
                }
                ResolvedFact::Fact(expr) => reserved.extend(expr.vars().map(|v| v.name)),
            }
        }
        let mut prefix = "@flatten-".to_string();
        while reserved.iter().any(|name| name.starts_with(&prefix)) {
            prefix.push('-');
        }
        let mut names = SymbolGen::new(prefix);
        let mut query = Self {
            facts: Vec::new(),
            premises: Vec::new(),
            roots: Vec::new(),
        };
        for fact in facts {
            let (fact, premise) = match fact {
                ResolvedFact::Eq(span, lhs, rhs) => {
                    let custom =
                        matches!(lhs, ResolvedExpr::Call(_, head, _) if head.is_custom_func());
                    let (lhs, left) = query.expression(lhs, &mut names);
                    let (rhs, right) = query.expression(rhs, &mut names);
                    (
                        ResolvedFact::Eq(span.clone(), lhs, rhs),
                        Premise {
                            left,
                            right,
                            custom,
                        },
                    )
                }
                ResolvedFact::Fact(expr) => {
                    let (expr, right) = query.expression(expr, &mut names);
                    (
                        ResolvedFact::Fact(expr),
                        Premise {
                            right,
                            ..Default::default()
                        },
                    )
                }
            };
            query.roots.push(query.facts.len());
            query.facts.push(fact);
            query.premises.push(premise);
        }
        query
    }

    fn expression(
        &mut self,
        expr: &ResolvedExpr,
        names: &mut SymbolGen,
    ) -> (ResolvedExpr, Vec<(usize, usize)>) {
        let ResolvedExpr::Call(..) = expr else {
            return (expr.clone(), Vec::new());
        };
        // Primitive expressions are already normalized by proof_normal_form.
        // Globals are leaves even after remove_globals replaces them by reads.
        let atoms = flatten_pattern(
            expr,
            None,
            &|expr| match expr {
                ResolvedExpr::Call(_, _, args) => args,
                _ => &[],
            },
            &|parent, _, child| {
                matches!(parent, ResolvedExpr::Call(_, ResolvedCall::Func(_), _))
                    && matches!(child, ResolvedExpr::Call(_, ResolvedCall::Func(f), _) if !f.role.is_global())
            },
            &mut |expr| {
                let var = ResolvedVar {
                    name: names.fresh("v"),
                    sort: expr.output_type(),
                    is_global_ref: false,
                };
                (Some(var.clone()), ResolvedExpr::Var(expr.span(), var))
            },
        );
        fn emit<'a>(
            query: &mut FlatQuery,
            atoms: &mut impl Iterator<
                Item = crate::flatten::PatternAtom<'a, ResolvedExpr, Option<ResolvedVar>>,
            >,
        ) -> (ResolvedExpr, Vec<(usize, usize)>, Option<usize>) {
            let atom = atoms.next().expect("one atom per source application");
            let mut right = Vec::with_capacity(atom.children.len());
            for (column, _) in atom.children {
                let (_, _, child) = emit(query, atoms);
                right.push((column, child.expect("a nested atom has a binding")));
            }
            let ResolvedExpr::Call(span, head, _) = atom.source else {
                unreachable!()
            };
            let flat = ResolvedExpr::Call(span.clone(), head.clone(), atom.arguments);
            if let Some(var) = atom.binding {
                let index = query.facts.len();
                let variable = ResolvedExpr::Var(span.clone(), var);
                query
                    .facts
                    .push(ResolvedFact::Eq(span.clone(), variable.clone(), flat));
                query.premises.push(Premise {
                    right,
                    ..Default::default()
                });
                (variable, Vec::new(), Some(index))
            } else {
                (flat, right, None)
            }
        }
        let (flat, children, _) = emit(self, &mut atoms.into_iter());
        (flat, children)
    }

    /// Compose flat premise proofs into proofs of the original query. A repeated
    /// dependency uses the same proof ID; no source term is assumed to exist.
    pub(super) fn lift(&self, store: &mut ProofBuilder<'_>, flat: &[ProofId]) -> Vec<ProofId> {
        assert_eq!(flat.len(), self.facts.len());
        let mut lifted = Vec::with_capacity(flat.len());
        for (&proof, premise) in flat.iter().zip(&self.premises) {
            let mut proof = proof;
            if premise.custom {
                for &(column, child) in &premise.left {
                    proof = congr(store, proof, column, lifted[child]);
                }
                if !premise.left.is_empty() {
                    proof = store.reflexive(proof);
                }
            } else if !premise.left.is_empty() {
                proof = sym(store, proof);
                for &(column, child) in &premise.left {
                    proof = congr(store, proof, column, lifted[child]);
                }
                proof = sym(store, proof);
            }
            for &(column, child) in &premise.right {
                proof = congr(store, proof, column, lifted[child]);
            }
            lifted.push(proof);
        }
        self.roots.iter().map(|&root| lifted[root]).collect()
    }
}

pub(crate) fn flatten_program(program: Vec<ResolvedNCommand>) -> Vec<ResolvedNCommand> {
    program
        .into_iter()
        .map(|command| match command {
            ResolvedNCommand::NormRule { mut rule } => {
                rule.body = FlatQuery::for_rule(&rule).facts;
                ResolvedNCommand::NormRule { rule }
            }
            ResolvedNCommand::Fail(span, commands) => {
                ResolvedNCommand::Fail(span, flatten_program(commands))
            }
            other => {
                other.visit_queries(&mut |facts| FlatQuery::new(&facts, HashSet::default()).facts)
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::super::congruence_lifting::Synthesis;
    use super::super::proof_format::{Justification, Proof, ProofStore, Proposition};
    use super::*;
    use crate::{EGraph, TermDag};

    fn check_lift(reverse_child: bool) -> Result<(), super::super::proof_checker::ProofCheckError> {
        let mut graph = EGraph::new_with_proofs();
        graph
            .parse_and_run_program(
                None,
                "
            (datatype E (A) (B) (F E))
            (union (A) (B)) (F (B))
            (rule ((= x (F (A)))) ((F x)) :name \"nested\")
        ",
            )
            .unwrap();
        let rule = graph
            .proof_check_program
            .iter()
            .find_map(|command| match command {
                ResolvedNCommand::NormRule { rule } => Some(rule),
                _ => None,
            })
            .unwrap();
        let query = FlatQuery::for_rule(rule);
        assert_eq!(query.facts.len(), 2);
        assert_eq!(query.roots, [1]);
        let mut dag = TermDag::default();
        let a = dag.app("A".into(), vec![]);
        let b = dag.app("B".into(), vec![]);
        let fb = dag.app("F".into(), vec![b]);
        let mut store = ProofStore::new(dag, Default::default(), Default::default());
        // Both orientations are valid source axioms, but only B=A can expand
        // the child of F(B). The independent checker must catch the wrong one.
        let child = if reverse_child {
            Proposition::new(a, b)
        } else {
            Proposition::new(b, a)
        };
        let child = store
            .id_to_proof
            .push(Proof::new(child, Justification::Fiat));
        let parent = store
            .id_to_proof
            .push(Proof::new(Proposition::new(fb, fb), Justification::Fiat));
        let lifted = query.lift(
            &mut ProofBuilder {
                store: &mut store,
                synthesis: &mut Synthesis::default(),
            },
            &[child, parent],
        );
        assert_eq!(lifted.len(), 1);
        if !reverse_child {
            assert_eq!(
                store.term_dag.to_string(store.get(lifted[0]).rhs()),
                "(F (A))"
            );
        }
        store
            .check_proof(lifted[0], &graph.proof_check_program)
            .map(|_| ())
    }

    #[test]
    fn lifting_reconstructs_a_nested_premise_from_existing_equalities() {
        check_lift(false).unwrap();
    }

    #[test]
    fn checker_rejects_a_child_proof_in_the_wrong_coordinates() {
        assert!(check_lift(true).is_err());
    }
}
