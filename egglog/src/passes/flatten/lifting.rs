//! Lift proofs about a flattened program to the program before flattening.

use super::{binds, binds_side, is_flat, reads};
use crate::ast::{ResolvedExpr, ResolvedFact, ResolvedRule};
use crate::proofs::proof_builder::ProofBuilder;
use crate::proofs::proof_format::ProofId;

/// Lift the bindings flattening introduced beneath `expr`. For each argument
/// it replaced by a variable whose term differs from the argument's, returns
/// the argument's position and a proof that the variable equals the argument
/// as written.
fn lift_bindings(
    expr: &ResolvedExpr,
    flat: &mut impl Iterator<Item = ProofId>,
    proofs: &mut ProofBuilder,
) -> Vec<(usize, ProofId)> {
    let ResolvedExpr::Call(_, _, arguments) = expr else {
        return Vec::new();
    };
    let mut bindings = Vec::new();
    for (position, argument) in arguments.iter().enumerate() {
        if !binds(expr, argument) {
            continue;
        }
        let nested = lift_bindings(argument, flat, proofs);
        let mut proof = flat.next().expect("one proof per flat fact");
        // A primitive's variable holds the value the primitive computes,
        // which is the term the argument stands for as written.
        if !reads(argument) {
            continue;
        }
        for (position, binding) in nested {
            proof = proofs.congr(proof, position, binding);
        }
        bindings.push((position, proof));
    }
    bindings
}

/// Lift the proofs of one source fact's flat facts to a proof of that fact.
fn lift_fact(
    fact: &ResolvedFact,
    flat: &mut impl Iterator<Item = ProofId>,
    proofs: &mut ProofBuilder,
) -> ProofId {
    let (lhs, rhs) = match fact {
        ResolvedFact::Eq(_, lhs, rhs) => (Some(lhs), rhs),
        ResolvedFact::Fact(expr) => (None, expr),
    };
    let left = lhs.map_or_else(Vec::new, |lhs| lift_bindings(lhs, flat, proofs));
    let right = lift_bindings(rhs, flat, proofs);
    let bound = lhs.is_some_and(|lhs| binds_side(lhs, rhs));
    let binding = bound.then(|| flat.next().expect("one proof per flat fact"));
    let mut proof = flat.next().expect("one proof per flat fact");
    if let Some(mut binding) = binding {
        // The binding proves the variable equals the left call, and the
        // remaining fact that it equals the right side.
        for (position, step) in left {
            binding = proofs.congr(binding, position, step);
        }
        let back = proofs.sym(binding);
        proof = proofs.trans(back, proof);
    } else if !left.is_empty() {
        // Congruence rewrites the right endpoint. A custom-function fact is
        // proved by its reflexive row, whose arguments sit at these positions.
        let custom = match fact {
            ResolvedFact::Eq(_, ResolvedExpr::Call(_, head, _), _) => head.is_custom_func(),
            _ => false,
        };
        if !custom {
            proof = proofs.sym(proof);
        }
        for (position, binding) in left {
            proof = proofs.congr(proof, position, binding);
        }
        proof = if custom {
            proofs.reflexive(proof)
        } else {
            proofs.sym(proof)
        };
    }
    for (position, binding) in right {
        proof = proofs.congr(proof, position, binding);
    }
    proof
}

/// Lift proofs about a flattened program to proofs about the program before
/// flattening. `before` gives that program's rule of a name.
///
/// On entry, every rule step in `proofs` has one premise for each fact of its
/// rule's flat query, in order, and a substitution for that query's
/// variables. On return, each has one premise for each fact the rule had
/// before flattening and binds only that rule's variables. Other steps and
/// all conclusions are unchanged. Panics if a rule step does not have this
/// form.
pub(crate) fn lift<'r>(before: &dyn Fn(&str) -> &'r ResolvedRule, proofs: &mut ProofBuilder) {
    proofs.rewrite_rule_steps(&mut |proofs, name, premises, substitution| {
        let rule = before(name);
        if rule.body.iter().all(is_flat) {
            return;
        }
        let mut flat = premises.iter().copied();
        let lifted: Vec<ProofId> = rule
            .body
            .iter()
            .map(|fact| lift_fact(fact, &mut flat, proofs))
            .collect();
        assert!(
            flat.next().is_none(),
            "rule {name} has more premises than flat facts"
        );
        *substitution = proofs.store.unify_body(&rule.body, &lifted);
        *premises = lifted;
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{ResolvedNCommand, ResolvedVar};
    use crate::passes::congruence::Origin;
    use crate::passes::flatten::flat_rule;
    use crate::passes::{Lifting, Lowered, PASSES, Pass, Proved};
    use crate::proofs::proof_format::{Justification, Proof, ProofStore, Proposition};
    use crate::util::{HashMap, HashSet};
    use crate::{EGraph, TermDag, TermId};

    /// A firing of `(= x (F (A)))`, whose flat body binds `(A)` first: the
    /// program, its rule, and a store holding `child`, a proof of the flat
    /// fact binding `(A)`, and a proof of `(F (B))`.
    struct Nested {
        graph: EGraph,
        store: ProofStore,
        child: ProofId,
        parent: ProofId,
        terms: [TermId; 3],
    }

    fn nested(reverse_child: bool) -> Nested {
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
        let mut dag = TermDag::default();
        let a = dag.app("A".into(), vec![]);
        let b = dag.app("B".into(), vec![]);
        let fb = dag.app("F".into(), vec![b]);
        let ffb = dag.app("F".into(), vec![fb]);
        let mut store = ProofStore::new(dag, Default::default(), Default::default());
        // Both orientations are valid source axioms, but only B=A can expand
        // the child of F(B).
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
        Nested {
            graph,
            store,
            child,
            parent,
            terms: [b, fb, ffb],
        }
    }

    fn rule(program: &[ResolvedNCommand]) -> &ResolvedRule {
        program
            .iter()
            .find_map(|command| match command {
                ResolvedNCommand::NormRule { rule } => Some(rule),
                _ => None,
            })
            .unwrap()
    }

    #[test]
    fn lifting_reconstructs_a_nested_premise_from_existing_equalities() {
        let Nested {
            graph,
            store,
            child,
            parent,
            terms: [b, fb, ffb],
        } = nested(false);
        let program = graph.proof_checking_program();
        let rule = rule(program);
        let (flat, _) = flat_rule(rule);
        let [ResolvedFact::Eq(_, ResolvedExpr::Var(_, bound), _), _] = flat.body.as_slice() else {
            panic!("the flat body binds (A), then states the fact")
        };
        let bound: &ResolvedVar = bound;
        let mut proofs = ProofBuilder::new(store);
        let mut flat = [child, parent].into_iter();
        let premise = lift_fact(&rule.body[0], &mut flat, &mut proofs);
        assert!(flat.next().is_none());
        assert_eq!(
            proofs
                .store
                .term_dag
                .to_string(proofs.store.get(premise).rhs()),
            "(F (A))"
        );
        let step = proofs.store.id_to_proof.push(Proof::new(
            Proposition::new(ffb, ffb),
            Justification::Rule {
                name: rule.name.clone(),
                premise_proofs: vec![child, parent],
                substitution: [(bound.name.clone(), b), ("x".to_owned(), fb)]
                    .into_iter()
                    .collect(),
            },
        ));
        lift(&|_| rule, &mut proofs);
        let Justification::Rule {
            premise_proofs,
            substitution,
            ..
        } = proofs.store.get(step).justification()
        else {
            unreachable!()
        };
        assert_eq!(premise_proofs, &[premise]);
        assert_eq!(substitution.keys().collect::<Vec<_>>(), ["x"]);
        proofs.store.check_proof(premise, program).unwrap();
        proofs.store.check_proof(step, program).unwrap();
    }

    /// The checker rejects the nested premise built from a child proof in
    /// the wrong orientation. [`congr`] refuses to build it, so it is stated
    /// by hand.
    #[test]
    fn checker_rejects_a_child_proof_in_the_wrong_coordinates() {
        let Nested {
            graph,
            mut store,
            child,
            parent,
            terms: [_, fb, _],
        } = nested(true);
        let premise = store.id_to_proof.push(Proof::new(
            Proposition::new(fb, fb),
            Justification::Congr {
                proof: parent,
                child_index: 0,
                child_proof: child,
            },
        ));
        assert!(
            store
                .check_proof(premise, graph.proof_checking_program())
                .is_err()
        );
    }

    /// The proofs are about the flattened program until flattening is undone,
    /// and about the program as written after.
    #[test]
    fn lifts_a_checked_proof_of_the_flattened_program() {
        let mut graph = EGraph::new_with_proofs();
        graph
            .parse_and_run_program(
                None,
                "
            (datatype E (A) (B) (F E) (G E E))
            (F (G (A) (A)))
            (union (A) (B))
            (rule ((= x (F (G y (B))))) ((G x y)) :name \"nested\")
            (run 1)
        ",
            )
            .unwrap();
        let program = graph.proof_checking_program();
        // Every row a firing of the rule wrote.
        let registry = graph.provenance_registry.as_ref().unwrap();
        let mut rows = Vec::new();
        for table in graph.functions.values() {
            let outputs = &table.func_type.outputs;
            if outputs.len() < 3
                || outputs[outputs.len() - 2].name() != graph.proof_state.proof_datatype
            {
                continue;
            }
            let evidence = table.func_type.input.len() + outputs.len() - 2;
            graph.backend.for_each(table.backend_id, |row| {
                let index = row.vals[evidence + 1];
                let index = graph.backend.base_values().unwrap::<i64>(index);
                let (list, _) = registry.writes[index as usize / 2];
                if matches!(&registry.origins[list], Some(Origin::Rule(_))) {
                    rows.push((row.vals[evidence], row.vals[evidence + 1]));
                }
            });
        }
        assert!(!rows.is_empty());
        // Flattening changes no conclusion of a top-level action, so the
        // program with only its rules lowered checks the same proofs.
        let lowered = Lowered::new(program);
        let flattened: Vec<_> = program
            .iter()
            .map(|command| match command {
                ResolvedNCommand::NormRule { rule } => {
                    let rule = lowered.rule(Pass::ConstructInto, &rule.name).unwrap();
                    ResolvedNCommand::NormRule { rule: rule.clone() }
                }
                command => command.clone(),
            })
            .collect();
        let store = ProofStore::new(TermDag::default(), HashMap::default(), HashSet::default());
        let mut proofs = ProofBuilder::new(store);
        let mut lifting = Lifting {
            graph: &graph,
            lowered: &lowered,
            proofs: &mut proofs,
        };
        let flattening = PASSES.iter().position(|&pass| pass == Pass::Flattening);
        let (through, after) = PASSES.split_at(flattening.unwrap() + 1);
        let mut proved = Proved::Recorded(rows);
        for pass in after.iter().rev() {
            proved = pass.lift(proved, &mut lifting).unwrap();
        }
        let roots = proved.proofs();
        for &root in &roots {
            let store = &mut lifting.proofs.store;
            store.check_proof(root, &flattened).unwrap();
            assert!(store.check_proof(root, program).is_err());
        }
        let mut proved = Proved::Proofs(roots.clone());
        for pass in through.iter().rev() {
            proved = pass.lift(proved, &mut lifting).unwrap();
        }
        for root in proved.proofs() {
            let store = &mut lifting.proofs.store;
            store.check_proof(root, program).unwrap();
            assert!(store.check_proof(root, &flattened).is_err());
        }
    }
}
