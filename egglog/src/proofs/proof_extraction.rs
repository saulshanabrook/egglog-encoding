#![doc = include_str!("proof_extraction.md")]

use crate::TermDag;
use crate::ast::{Fact, NCommand, ResolvedNCommand, desugar::desugar_prove};
use crate::proofs::congruence_lifting::global_bindings;
use crate::proofs::flatten::lift as lift_flattening;
use crate::proofs::proof_builder::{ProofBuilder, Synthesis};
use crate::proofs::proof_format::{Justification, ProofId, ProofStore};
use crate::proofs::proof_origin::{ProofVisitor, visit_origins};
use crate::util::HashSet;
use crate::{EGraph, Error as EgglogError, ResolvedCall, Value};
use thiserror::Error;

impl EGraph {
    /// The original resolved commands used to check proofs in this graph.
    pub fn proof_checking_program(&self) -> &[ResolvedNCommand] {
        &self.proof_check_program
    }
    /// Prove a query while visiting its recorded source positions during lifting.
    /// The visitor borrows temporary lifting state; returned proof IDs are stable.
    pub fn prove_facts_with_visitor(
        &mut self,
        facts: Vec<Fact>,
        visit: &mut ProofVisitor<'_>,
    ) -> Result<(ProofStore, ProofId), EgglogError> {
        let span = crate::span!();
        let mut commands = desugar_prove(&mut self.parser, span.clone(), facts);
        let Some(NCommand::ProveExists(_, name)) = commands.pop() else {
            unreachable!("query desugaring ends with prove-exists")
        };
        self.run_program(commands.iter().map(NCommand::to_command).collect())?;
        let call = ResolvedCall::Func(self.functions[&name].func_type.clone());
        self.prove_exists_with(&call, Some(visit))
            .map_err(|error| EgglogError::ProofError { span, error })
    }
}

#[derive(Debug, Error)]
pub enum ProveExistsError {
    #[error("prove-exists requires a constructor")]
    RequiresConstructor,
    #[error("prove-exists does not support primitives")]
    PrimitivesUnsupported,
    #[error("Could not find a proof due to query not matching (constructor {constructor}).")]
    QueryDidNotMatch { constructor: String },
}

/// The one premise of the rule an existence proof wraps, or `None` when it
/// wraps no such rule. A view row's proof states the rule head's own conclusion
/// reflexivized — `Trans(p, Sym(p))` or `Trans(Sym(p), p)` — so the search looks
/// through those steps to the rule row itself.
fn wrapped_premise(store: &ProofStore, proof_id: ProofId) -> Option<ProofId> {
    let reflexivized = |left: ProofId, right: ProofId| match store.get(left).justification() {
        Justification::Sym(inner) if *inner == right => Some(right),
        _ => match store.get(right).justification() {
            Justification::Sym(inner) if *inner == left => Some(left),
            _ => None,
        },
    };
    let mut id = proof_id;
    loop {
        match store.get(id).justification() {
            Justification::Rule { premise_proofs, .. } => {
                return match premise_proofs.as_slice() {
                    [premise] => Some(*premise),
                    _ => None,
                };
            }
            Justification::Trans(left, right) => id = reflexivized(*left, *right)?,
            _ => return None,
        }
    }
}

impl EGraph {
    /// Prove that a row of `call`'s view exists, or fail if no proof can be
    /// found. Any encoded function has such a view, so this reaches a custom
    /// function's rows too, not only a constructor's.
    pub(crate) fn prove_exists(
        &mut self,
        call: &ResolvedCall,
    ) -> Result<(ProofStore, ProofId), ProveExistsError> {
        self.prove_exists_with(call, None)
    }

    pub(crate) fn prove_exists_with(
        &mut self,
        call: &ResolvedCall,
        visit: Option<&mut ProofVisitor<'_>>,
    ) -> Result<(ProofStore, ProofId), ProveExistsError> {
        let func = match call {
            ResolvedCall::Func(func) => func,
            ResolvedCall::Primitive(_) => {
                return Err(ProveExistsError::PrimitivesUnsupported);
            }
            ResolvedCall::Values(_) => {
                return Err(ProveExistsError::RequiresConstructor);
            }
        };

        // The witness is a row of the function's view, whose proof column states
        // `eclass = f(children)` — the constructor's existence. The guards below
        // only catch a name the encoding never rewrote.
        let Some(view) = self.functions.get(&func.name) else {
            return Err(ProveExistsError::RequiresConstructor);
        };
        let view_id = view.backend_id;
        let named = func.name.clone();
        if view.func_type.outputs.is_empty() {
            return Err(ProveExistsError::RequiresConstructor);
        }
        // The view row is `[children…, value, firing, index]`.
        let index = view.func_type.input.len() + view.func_type.outputs.len() - 1;

        // Pick the lexicographically-smallest row as the witness rather than the
        // first row in storage iteration order. This keeps extracted existence
        // proofs and their snapshots stable.
        let mut best_row: Option<Vec<Value>> = None;
        self.backend.for_each(view_id, |row| {
            if best_row.as_deref().is_none_or(|best| row.vals < best) {
                best_row = Some(row.vals.to_vec());
            }
        });
        let evidence = best_row
            .map(|row| (row[index - 1], row[index]))
            .ok_or_else(|| ProveExistsError::QueryDidNotMatch {
                constructor: named.clone(),
            })?;

        let container_normalizers = self
            .type_info
            .sorts
            .values()
            .filter_map(|sort| sort.rebuild_container_normalizer())
            .collect();
        // A base sort's value-constructor head is treated by the checker as an
        // unambiguous value marker, so it must resolve to exactly one primitive
        // (no overloads) — otherwise ignoring the head would be unsound.
        let mut prim_value_constructors: HashSet<String> = HashSet::default();
        for sort in self.type_info.sorts.values() {
            if let Some(head) = sort.prim_value_constructor() {
                let count = self.type_info.get_prims(&head).map_or(0, <[_]>::len);
                assert!(
                    count == 1,
                    "sort `{}` declares `{head}` as its primitive value constructor, but `{head}` \
                     resolves to {count} primitives; a value constructor must name exactly one \
                     primitive (no overloads)",
                    sort.name(),
                );
                prim_value_constructors.insert(head);
            }
        }
        let registry = self
            .provenance_registry
            .as_ref()
            .unwrap_or_else(|| panic!("no recorded provenance to prove {named} from"));
        let program = self.proof_check_program.as_slice();
        let mut proof_store = ProofStore::new(
            TermDag::default(),
            container_normalizers,
            prim_value_constructors,
        );
        let globals = global_bindings(program, &mut proof_store.term_dag)
            .unwrap_or_else(|_| panic!("failed to gather globals from program"));
        let mut synthesis = Synthesis::default();
        let mut proofs = ProofBuilder {
            store: &mut proof_store,
            synthesis: &mut synthesis,
        };
        let proof_id = registry
            .lift(self, &[evidence], &globals, &mut proofs)
            .unwrap_or_else(|error| panic!("could not reconstruct proof of {named}: {error}"))[0];
        lift_flattening(program, &mut proofs);
        if let Some(visit) = visit {
            let conclusions = proofs.conclusions(&[proof_id]);
            visit_origins(program, &proof_store, &conclusions, visit);
        }

        // If the existence proof is a single-premise rule, strip that wrapping rule
        // and use its premise; otherwise use the proof as-is (an existence proof need
        // not be rule-justified — `check_proof` below validates it either way). Which
        // shape arises depends on the witness row, chosen deterministically above, so
        // this is stable across runs.
        let extra_rule_removed = wrapped_premise(&proof_store, proof_id).unwrap_or(proof_id);

        // Check the proof before simplification
        if self.proof_state.verify_proofs
            && let Result::Err(e) =
                proof_store.check_proof(extra_rule_removed, &self.proof_check_program)
        {
            log::debug!(
                "failing existence proof:\n{}",
                proof_store.proof_to_string(extra_rule_removed)
            );
            panic!("Existence proof should be valid before simplification: {e}");
        }

        // Extensions may need the original rule premises for proof translation.
        let simplified_proof = if !self.proof_state.simplify_proofs {
            extra_rule_removed
        } else {
            proof_store.simplify(extra_rule_removed)
        };

        // Check the proof after simplification
        if self.proof_state.verify_proofs {
            proof_store
                .check_proof(simplified_proof, &self.proof_check_program)
                .expect("simplified existence proof should still be valid");
        }

        Ok((proof_store, simplified_proof))
    }
}
