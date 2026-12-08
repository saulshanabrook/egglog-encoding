#![doc = include_str!("flatten.md")]

use crate::ResolvedCall;
use crate::ast::{
    ResolvedExpr, ResolvedExprExt, ResolvedFact, ResolvedNCommand, ResolvedRule, ResolvedVar,
};
use crate::flatten::{PatternAtom, flatten_pattern};
use crate::util::{FreshGen, HashMap, HashSet, IndexMap, SymbolGen};

use super::congruence_lifting::ProofBuilder;
use super::proof_checker::is_container_side_condition;
use super::proof_format::{Justification, ProofId};
use super::proof_head::{congr, sym};

/// Whether flattening replaces `child`, an argument of `parent`, by a variable.
fn binds(parent: &ResolvedExpr, child: &ResolvedExpr) -> bool {
    // Primitive expressions are already normalized by proof_normal_form.
    // Globals are leaves even after remove_globals replaces them by reads.
    matches!(parent, ResolvedExpr::Call(_, ResolvedCall::Func(_), _))
        && matches!(child, ResolvedExpr::Call(_, ResolvedCall::Func(f), _) if !f.role.is_global())
}

/// The arguments of `expr` that flattening replaces, with their positions.
fn bound_arguments(expr: &ResolvedExpr) -> impl Iterator<Item = (usize, &ResolvedExpr)> {
    let arguments = match expr {
        ResolvedExpr::Call(_, _, arguments) => arguments.as_slice(),
        _ => &[],
    };
    arguments
        .iter()
        .enumerate()
        .filter(move |(_, argument)| binds(expr, argument))
}

/// Whether flattening replaces an argument of `fact`.
fn flattens(fact: &ResolvedFact) -> bool {
    let (lhs, rhs) = match fact {
        ResolvedFact::Eq(_, lhs, rhs) => (Some(lhs), rhs),
        ResolvedFact::Fact(expr) => (None, expr),
    };
    lhs.into_iter()
        .chain([rhs])
        .any(|expr| bound_arguments(expr).next().is_some())
}

/// Flatten `expr` into `facts`, returning what remains in its place.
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
            let var = ResolvedVar {
                name: names.fresh("v"),
                sort: expr.output_type(),
                is_global_ref: false,
            };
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

/// Flatten a query. Fresh variables avoid `reserved` and the query's own names.
fn flatten_query(facts: &[ResolvedFact], mut reserved: HashSet<String>) -> Vec<ResolvedFact> {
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
    let mut flat = Vec::new();
    for fact in facts {
        let fact = match fact {
            ResolvedFact::Eq(span, lhs, rhs) => {
                let lhs = flatten_expr(lhs, &mut names, &mut flat);
                let rhs = flatten_expr(rhs, &mut names, &mut flat);
                ResolvedFact::Eq(span.clone(), lhs, rhs)
            }
            ResolvedFact::Fact(expr) => {
                ResolvedFact::Fact(flatten_expr(expr, &mut names, &mut flat))
            }
        };
        flat.push(fact);
    }
    flat
}

/// The body of `rule` after flattening.
pub(crate) fn flat_body(rule: &ResolvedRule) -> Vec<ResolvedFact> {
    let mut reserved = HashSet::default();
    rule.head.visit_vars(&mut |_, var| {
        reserved.insert(var.name.clone());
    });
    flatten_query(&rule.body, reserved)
}

/// Flatten queries in a resolved program already in proof normal form.
pub(crate) fn flatten_program(program: Vec<ResolvedNCommand>) -> Vec<ResolvedNCommand> {
    program
        .into_iter()
        .map(|command| match command {
            ResolvedNCommand::NormRule { mut rule } => {
                rule.body = flat_body(&rule);
                ResolvedNCommand::NormRule { rule }
            }
            ResolvedNCommand::Fail(span, commands) => {
                ResolvedNCommand::Fail(span, flatten_program(commands))
            }
            other => other.visit_queries(&mut |facts| flatten_query(&facts, HashSet::default())),
        })
        .collect()
}

/// Lift the bindings flattening introduced beneath `expr`. For each replaced
/// argument, returns its position and a proof that its variable equals the
/// argument as written.
fn lift_bindings(
    expr: &ResolvedExpr,
    flat: &mut impl Iterator<Item = ProofId>,
    proofs: &mut ProofBuilder<'_>,
) -> Vec<(usize, ProofId)> {
    bound_arguments(expr)
        .map(|(position, argument)| {
            let nested = lift_bindings(argument, flat, proofs);
            let mut proof = flat.next().expect("one proof per flat fact");
            for (position, binding) in nested {
                proof = congr(proofs, proof, position, binding);
            }
            (position, proof)
        })
        .collect()
}

/// Lift the proofs of one source fact's flat facts to a proof of that fact.
fn lift_fact(
    fact: &ResolvedFact,
    flat: &mut impl Iterator<Item = ProofId>,
    proofs: &mut ProofBuilder<'_>,
) -> ProofId {
    let (left, right) = match fact {
        ResolvedFact::Eq(_, lhs, rhs) => (
            lift_bindings(lhs, flat, proofs),
            lift_bindings(rhs, flat, proofs),
        ),
        ResolvedFact::Fact(expr) => (Vec::new(), lift_bindings(expr, flat, proofs)),
    };
    let mut proof = flat.next().expect("one proof per flat fact");
    if !left.is_empty() {
        // Congruence rewrites the right endpoint. A custom-function fact is
        // proved by its reflexive row, whose arguments sit at these positions.
        let custom = match fact {
            ResolvedFact::Eq(_, ResolvedExpr::Call(_, head, _), _) => head.is_custom_func(),
            _ => false,
        };
        if !custom {
            proof = sym(proofs, proof);
        }
        for (position, binding) in left {
            proof = congr(proofs, proof, position, binding);
        }
        proof = if custom {
            proofs.reflexive(proof)
        } else {
            sym(proofs, proof)
        };
    }
    for (position, binding) in right {
        proof = congr(proofs, proof, position, binding);
    }
    proof
}

/// Lift a proof about the flattened program to a proof about the program
/// before flattening, whose rules are `rules`.
///
/// On entry, every rule step in `proofs` has one premise for each fact of its
/// rule's [`flat_body`], in order, and a substitution for that body's
/// variables. On return, each has one premise for each fact the rule was
/// written with and binds only the rule's own variables. Other steps and all
/// conclusions are unchanged. Panics if a rule step does not have this form.
pub(crate) fn lift(rules: &HashMap<&str, &ResolvedRule>, proofs: &mut ProofBuilder<'_>) {
    let steps: Vec<ProofId> = proofs
        .store
        .proofs()
        .filter(|(_, proof)| matches!(proof.justification(), Justification::Rule { .. }))
        .map(|(id, _)| id)
        .collect();
    for step in steps {
        let Justification::Rule {
            name,
            premise_proofs,
            ..
        } = proofs.store.get(step).justification()
        else {
            unreachable!()
        };
        let rule = rules[name.as_str()];
        if !rule.body.iter().any(flattens) {
            continue;
        }
        let mut flat = premise_proofs.clone().into_iter();
        let premises: Vec<ProofId> = rule
            .body
            .iter()
            .map(|fact| lift_fact(fact, &mut flat, proofs))
            .collect();
        assert!(
            flat.next().is_none(),
            "rule {} has more premises than flat facts",
            rule.name
        );
        let mut bindings = IndexMap::default();
        for (fact, &premise) in rule.body.iter().zip(&premises) {
            if !is_container_side_condition(fact) {
                proofs.store.unify_fact(fact, premise, &mut bindings);
            }
        }
        let Justification::Rule {
            premise_proofs,
            substitution,
            ..
        } = &mut proofs.store.id_to_proof[step].justification
        else {
            unreachable!()
        };
        // The flat substitution already omits globals; it adds only the
        // variables flattening introduced.
        bindings.retain(|variable, _| substitution.contains_key(variable));
        *premise_proofs = premises;
        *substitution = bindings;
    }
}

#[cfg(test)]
mod tests {
    use super::super::congruence_lifting::{CongruenceLifter, Synthesis, global_bindings};
    use super::super::proof_checker::ProofCheckError;
    use super::super::proof_format::{Proof, ProofStore, Proposition};
    use super::*;
    use crate::{EGraph, TermDag};
    use egglog_numeric_id::DenseIdMap;

    /// Lift a firing of `(= x (F (A)))`, whose flat body binds `(A)` first.
    /// Returns the result of checking the lifted premise and the lifted step.
    fn check_lift(reverse_child: bool) -> [Result<(), ProofCheckError>; 2] {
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
        let program = &graph.proof_check_program;
        let rule = program
            .iter()
            .find_map(|command| match command {
                ResolvedNCommand::NormRule { rule } => Some(rule),
                _ => None,
            })
            .unwrap();
        assert_eq!(flat_body(rule).len(), 2);
        let mut dag = TermDag::default();
        let a = dag.app("A".into(), vec![]);
        let b = dag.app("B".into(), vec![]);
        let fb = dag.app("F".into(), vec![b]);
        let ffb = dag.app("F".into(), vec![fb]);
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
        let mut synthesis = Synthesis::default();
        let mut proofs = ProofBuilder {
            store: &mut store,
            synthesis: &mut synthesis,
        };
        let mut flat = [child, parent].into_iter();
        let premise = lift_fact(&rule.body[0], &mut flat, &mut proofs);
        assert!(flat.next().is_none());
        if reverse_child {
            // Lifting a step assumes valid premises, so only the premise is checked.
            return [store.check_proof(premise, program).map(|_| ()), Ok(())];
        }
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
                substitution: [("@flatten-v".to_owned(), b), ("x".to_owned(), fb)]
                    .into_iter()
                    .collect(),
            },
        ));
        lift(
            &HashMap::from_iter([(rule.name.as_str(), rule)]),
            &mut proofs,
        );
        let Justification::Rule {
            premise_proofs,
            substitution,
            ..
        } = store.get(step).justification()
        else {
            unreachable!()
        };
        assert_eq!(premise_proofs, &[premise]);
        assert_eq!(substitution.keys().collect::<Vec<_>>(), ["x"]);
        [
            store.check_proof(premise, program).map(|_| ()),
            store.check_proof(step, program).map(|_| ()),
        ]
    }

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
        let mut terms = TermDag::default();
        let a = terms.app("A".into(), vec![]);
        let inner = terms.app("G".into(), vec![a, a]);
        let matched = terms.app("F".into(), vec![inner]);
        let built = terms.app("G".into(), vec![matched, a]);
        let sort = graph.get_sort_by_name("E").unwrap().clone();
        let recorded = graph
            .record_existing_terms(&terms, &[(built, sort)])
            .unwrap();
        let program = &graph.proof_check_program[..recorded.program_len];
        let mut store = ProofStore::new(
            recorded.raw.term_dag.clone(),
            recorded.normalizers.clone(),
            recorded.value_heads.clone(),
        );
        let globals = global_bindings(program, &mut store.term_dag).unwrap();
        let mut synthesis = Synthesis::default();
        let mut proofs = ProofBuilder {
            store: &mut store,
            synthesis: &mut synthesis,
        };
        let mut ids = DenseIdMap::new();
        let mut lifting = CongruenceLifter::new(program, &globals, &recorded.raw, &mut ids);
        let roots: Vec<_> = recorded
            .roots
            .iter()
            .map(|&root| lifting.proof(&mut proofs, root))
            .collect();
        let flattened = flatten_program(program.to_vec());
        for &root in &roots {
            proofs.store.check_proof(root, &flattened).unwrap();
            assert!(proofs.store.check_proof(root, program).is_err());
        }
        lift(lifting.rules(), &mut proofs);
        for &root in &roots {
            proofs.store.check_proof(root, program).unwrap();
            assert!(proofs.store.check_proof(root, &flattened).is_err());
        }
    }

    #[test]
    fn lifting_reconstructs_a_nested_premise_from_existing_equalities() {
        let [premise, step] = check_lift(false);
        premise.unwrap();
        step.unwrap();
    }

    #[test]
    fn checker_rejects_a_child_proof_in_the_wrong_coordinates() {
        assert!(check_lift(true)[0].is_err());
    }
}
