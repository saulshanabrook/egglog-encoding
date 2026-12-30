//! Build equality proofs in a shared arena.

use super::proof_checker::is_container_side_condition;
use super::proof_format::{HeadConclusion, Justification, Proof, ProofId, ProofStore, Proposition};
use crate::{
    ResolvedCall, Term, TermId,
    ast::{ResolvedExpr, ResolvedFact},
    util::{HEntry, HashMap, HashSet, IEntry, IndexMap},
};

/// The proofs already built in one [`ProofStore`], by what they are, so each
/// distinct proof is one node. It is valid for that store alone.
#[derive(Default)]
struct Synthesis {
    synthesized: HashMap<SynthKey, ProofId>,
    rule_firings: HashMap<(String, Vec<ProofId>), RuleFiringId>,
}

/// A firing's identity within one lifting arena, like the proof IDs it contains.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct RuleFiringId(usize);

/// What a synthesized proof is, for sharing one node per distinct value.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum SynthKey {
    /// A rule head's own conclusion: its interned firing and proof column.
    Rule(RuleFiringId, usize),
    Merge(String, ProofId, ProofId, usize),
    Action(usize, usize, Option<bool>),
    Sym(ProofId),
    Trans(ProofId, ProofId),
    Congr(ProofId, usize, ProofId),
    /// A positional projection from an existing proof.
    Proj(ProofId, usize),
    /// The canonicalization of a proof's container right-hand side.
    Normalize(ProofId),
    /// A fact that needs no premise.
    Fiat(TermId, TermId),
    /// The marker standing for a container side condition's premise.
    SideCondition,
}

/// A [`ProofStore`] being added to, with the [`Synthesis`] of what was built
/// in it.
pub(crate) struct ProofBuilder {
    pub(super) store: ProofStore,
    synthesis: Synthesis,
}

impl ProofBuilder {
    pub(crate) fn new(store: ProofStore) -> Self {
        Self {
            store,
            synthesis: Synthesis::default(),
        }
    }

    /// Carry argument equalities through an evaluated container primitive.
    /// Its term form can reorder, flatten, or drop arguments, so rewriting uses
    /// element terms rather than the primitive's argument positions.
    pub(super) fn primitive_result(
        &mut self,
        own: ProofId,
        arguments: Vec<(usize, ProofId)>,
    ) -> ProofId {
        fn elements(
            builder: &mut ProofBuilder,
            proof: ProofId,
            reverse: bool,
            out: &mut Vec<ProofId>,
        ) {
            let proposition = &builder.store.get(proof).proposition;
            if proposition.lhs() == proposition.rhs() {
                return;
            }
            if !builder.store.is_container_term(proposition.lhs()) {
                out.push(if reverse { builder.sym(proof) } else { proof });
                return;
            }
            match builder.store.get(proof).justification().clone() {
                Justification::Sym(inner) => elements(builder, inner, !reverse, out),
                Justification::Trans(left, right) => {
                    let (first, second) = if reverse {
                        (right, left)
                    } else {
                        (left, right)
                    };
                    elements(builder, first, reverse, out);
                    elements(builder, second, reverse, out);
                }
                Justification::Congr {
                    proof: base,
                    child_proof,
                    ..
                } => {
                    elements(builder, base, reverse, out);
                    elements(builder, child_proof, reverse, out);
                }
                Justification::ContainerNormalize { proof } => {
                    elements(builder, proof, reverse, out)
                }
                _ => {}
            }
        }
        let mut steps = Vec::new();
        for (_, argument) in arguments {
            elements(self, argument, false, &mut steps);
        }
        let mut result = own;
        for step in steps {
            if self.store.is_container_term(self.store.get(result).rhs()) {
                result = self.store.expand_congr_all(result, step);
            } else if self.store.get(result).rhs() == self.store.get(step).lhs() {
                result = self.trans(result, step);
            }
        }
        self.store.normalize_step(result)
    }

    /// Add a proof, sharing one node per distinct `key`.
    pub(super) fn push_shared_proof(&mut self, key: SynthKey, proof: Proof) -> ProofId {
        match self.synthesis.synthesized.entry(key) {
            HEntry::Occupied(entry) => *entry.get(),
            HEntry::Vacant(entry) => {
                let id = self.store.id_to_proof.push(proof);
                entry.insert(id);
                id
            }
        }
    }

    /// Call `lift` on every rule step, with the name of the step's rule and
    /// its premises and substitution to replace.
    pub(super) fn rewrite_rule_steps(
        &mut self,
        lift: &mut dyn FnMut(
            &mut ProofBuilder,
            &str,
            &mut Vec<ProofId>,
            &mut IndexMap<String, TermId>,
        ),
    ) {
        let rule_step = |proof: &Proof| matches!(proof.justification(), Justification::Rule { .. });
        let steps = self.store.proofs().filter(|(_, proof)| rule_step(proof));
        let steps: Vec<ProofId> = steps.map(|(id, _)| id).collect();
        for step in steps {
            let Justification::Rule {
                name,
                premise_proofs,
                substitution,
            } = &mut self.store.id_to_proof[step].justification
            else {
                unreachable!()
            };
            let name = std::mem::take(name);
            let mut premises = std::mem::take(premise_proofs);
            let mut bindings = std::mem::take(substitution);
            lift(self, &name, &mut premises, &mut bindings);
            self.store.id_to_proof[step].justification = Justification::Rule {
                name,
                premise_proofs: premises,
                substitution: bindings,
            };
        }
    }

    /// The ID of the firing of the rule `name` with `premises`. Two calls
    /// return the same ID exactly when both arguments are equal.
    pub(super) fn rule_firing(&mut self, name: &str, premises: &[ProofId]) -> RuleFiringId {
        let next = RuleFiringId(self.synthesis.rule_firings.len());
        *self
            .synthesis
            .rule_firings
            .entry((name.to_owned(), premises.to_vec()))
            .or_insert(next)
    }

    /// Construct a positional projection, sharing it with every projection
    /// from the same proof and child index.
    pub(super) fn push_projection(&mut self, proof: ProofId, child_index: usize) -> ProofId {
        let child = self
            .store
            .term_child(self.store.id_to_proof[proof].rhs(), child_index);
        self.push_shared_proof(
            SynthKey::Proj(proof, child_index),
            Proof {
                proposition: Proposition::new(child, child),
                justification: Justification::Proj { proof, child_index },
            },
        )
    }

    /// `lhs = rhs` as a fact that needs no premise.
    pub(super) fn fiat(&mut self, lhs: TermId, rhs: TermId) -> ProofId {
        self.push_shared_proof(
            SynthKey::Fiat(lhs, rhs),
            Proof {
                proposition: Proposition::new(lhs, rhs),
                justification: Justification::Fiat,
            },
        )
    }

    /// `proof` followed by the canonicalization of its container right-hand
    /// side, which a structural `Congr` chain cannot express.
    pub(super) fn normalize(&mut self, proof: ProofId) -> ProofId {
        let lhs = self.store.get(proof).lhs();
        let rhs = self.store.get(proof).rhs();
        let normalized = self.store.normalize_container(rhs);
        self.push_shared_proof(
            SynthKey::Normalize(proof),
            Proof {
                proposition: Proposition::new(lhs, normalized),
                justification: Justification::ContainerNormalize { proof },
            },
        )
    }

    /// The premise of a container side condition. It proves nothing on its
    /// own: `check_side_condition` re-evaluates the side condition against
    /// the rule body, so its proposition is a placeholder.
    pub(super) fn side_condition(&mut self) -> ProofId {
        let placeholder = self
            .store
            .term_dag
            .app("@side-condition".to_string(), vec![]);
        self.push_shared_proof(
            SynthKey::SideCondition,
            Proof {
                proposition: Proposition::new(placeholder, placeholder),
                justification: Justification::Eval,
            },
        )
    }

    /// The head conclusions the proofs `roots` depend on: those of top-level
    /// actions in action order, then those of rule heads in proof order.
    pub(super) fn conclusions(&self, roots: &[ProofId]) -> Vec<(ProofId, HeadConclusion)> {
        let mut reachable = HashSet::default();
        let mut pending = roots.to_vec();
        while let Some(proof) = pending.pop() {
            if reachable.insert(proof) {
                pending.extend(self.store.get(proof).justification().premises());
            }
        }
        let mut conclusions: Vec<_> = self
            .synthesis
            .synthesized
            .iter()
            .filter_map(|(key, &proof)| {
                let conclusion = match *key {
                    SynthKey::Action(action, column, union) => HeadConclusion::Action {
                        action,
                        column,
                        union,
                    },
                    SynthKey::Rule(_, column) => HeadConclusion::Rule { column },
                    _ => return None,
                };
                reachable.contains(&proof).then_some((proof, conclusion))
            })
            .collect();
        conclusions.sort_unstable_by_key(|&(proof, conclusion)| match conclusion {
            HeadConclusion::Action { .. } => (false, Some(conclusion), proof),
            HeadConclusion::Rule { .. } => (true, None, proof),
        });
        conclusions
    }
}

impl ProofBuilder {
    /// `t = t` for the term `proof` ends at.
    pub(super) fn reflexive(&mut self, proof: ProofId) -> ProofId {
        let back = self.sym(proof);
        self.trans(back, proof)
    }

    /// Reverse an equality, sharing the result with other uses of its proof.
    pub(super) fn sym(&mut self, proof: ProofId) -> ProofId {
        let prop = self.store.get(proof).proposition().clone();
        self.push_shared_proof(
            SynthKey::Sym(proof),
            Proof {
                proposition: Proposition::new(prop.rhs, prop.lhs),
                justification: Justification::Sym(proof),
            },
        )
    }

    /// `Trans(left, right)`. Panics unless the two meet at the same middle term.
    pub(super) fn trans(&mut self, left: ProofId, right: ProofId) -> ProofId {
        let lhs = self.store.get(left).lhs();
        let rhs = self.store.get(right).rhs();
        assert_eq!(
            self.store.get(left).rhs(),
            self.store.get(right).lhs(),
            "transitivity requires matching middle terms"
        );
        self.push_shared_proof(
            SynthKey::Trans(left, right),
            Proof {
                proposition: Proposition::new(lhs, rhs),
                justification: Justification::Trans(left, right),
            },
        )
    }

    /// `Congr(base, child_index, child_proof)`: `base`'s right-hand side with the
    /// child at `child_index` rewritten by `child_proof`. Panics unless
    /// `child_proof` starts at that child.
    pub(super) fn congr(
        &mut self,
        base: ProofId,
        child_index: usize,
        child_proof: ProofId,
    ) -> ProofId {
        let lhs = self.store.get(base).lhs();
        let base_rhs = self.store.get(base).rhs();
        let child_rhs = self.store.get(child_proof).rhs();
        self.store
            .assert_congr_starts_at_child(base_rhs, child_index, child_proof);
        let rhs = self
            .store
            .replace_term_child(base_rhs, child_index, child_rhs);
        self.push_shared_proof(
            SynthKey::Congr(base, child_index, child_proof),
            Proof {
                proposition: Proposition::new(lhs, rhs),
                justification: Justification::Congr {
                    proof: base,
                    child_index,
                    child_proof,
                },
            },
        )
    }
}

/// `t = t` for the term `proof` starts at.
pub(super) fn reflexive_at_lhs(proofs: &mut ProofBuilder, proof: ProofId) -> ProofId {
    let back = proofs.sym(proof);
    proofs.trans(proof, back)
}

/// `t = t` for the term `proof` ends at; `proof` itself when it is already
/// reflexive.
pub(super) fn reflexive_at_rhs(proofs: &mut ProofBuilder, proof: ProofId) -> ProofId {
    let proposition = proofs.store.get(proof).proposition();
    if proposition.lhs == proposition.rhs {
        return proof;
    }
    proofs.reflexive(proof)
}

impl ProofStore {
    /// The substitution that `premises`, one for each fact of `body`, fix for
    /// the variables of `body`, in the order the variables first occur.
    pub(super) fn unify_body(
        &self,
        body: &[ResolvedFact],
        premises: &[ProofId],
    ) -> IndexMap<String, TermId> {
        assert_eq!(body.len(), premises.len(), "one premise for each fact");
        let mut substitution = IndexMap::default();
        for (fact, &premise) in body.iter().zip(premises) {
            // A container side condition's premise is a marker: the checker
            // binds its variables by evaluating the fact.
            if !is_container_side_condition(fact) {
                self.unify_fact(fact, premise, &mut substitution);
            }
        }
        substitution
    }

    /// Bind the fact's variables from the term its premise proof proves. A
    /// primitive call contributes no bindings of its own — the value it computes
    /// is read off the proof instead.
    pub(super) fn unify_fact(
        &self,
        fact: &ResolvedFact,
        proof_id: ProofId,
        subst: &mut IndexMap<String, TermId>,
    ) {
        let proof = &self.id_to_proof[proof_id];
        match fact {
            // In proof normal form, this is the only way that function calls appear.
            ResolvedFact::Eq(
                _span,
                ResolvedExpr::Call(_span2, head @ ResolvedCall::Func(_), args),
                ResolvedExpr::Var(_span3, v),
            ) if head.is_custom_func() => {
                let term = proof.rhs();
                let children = match self.term_dag.get(term) {
                    Term::App(head_name, children) if head_name == head.name() => children.clone(),
                    _ => panic!("expected function application term in proof rhs"),
                };
                // assert children length matches args length + 1 for bound var
                if children.len() != args.len() + 1 {
                    panic!(
                        "function call arity mismatch for {}: expected {}, got {}",
                        head.name(),
                        args.len() + 1,
                        children.len()
                    );
                }

                // unify the arguments before binding v to the last child, so the
                // substitution records the variables in the order the fact writes them
                for (arg_expr, child_term) in args.iter().zip(children.iter()) {
                    self.unify_expr(arg_expr, *child_term, subst);
                }
                let var_child_term = children.last().unwrap();
                self.add_to_subst(subst, &v.name, *var_child_term);
            }
            ResolvedFact::Eq(_, lhs_expr, rhs_expr) => {
                self.unify_expr(lhs_expr, proof.lhs(), subst);
                self.unify_expr(rhs_expr, proof.rhs(), subst);
            }
            ResolvedFact::Fact(expr) => {
                self.unify_expr(expr, proof.rhs(), subst);
            }
        }
    }

    fn add_to_subst(&self, subst: &mut IndexMap<String, TermId>, var: &str, term_id: TermId) {
        match subst.entry(var.to_string()) {
            IEntry::Vacant(entry) => {
                entry.insert(term_id);
            }
            IEntry::Occupied(entry) => {
                if *entry.get() != term_id {
                    panic!(
                        "conflicting substitutions for variable {}: {:?} vs {:?}",
                        var,
                        self.term_dag.get(*entry.get()),
                        self.term_dag.get(term_id)
                    );
                }
            }
        }
    }

    fn unify_expr(
        &self,
        expr: &ResolvedExpr,
        term_id: TermId,
        substitution: &mut IndexMap<String, TermId>,
    ) {
        match expr {
            ResolvedExpr::Lit(_, _lit) => (),
            ResolvedExpr::Var(_, var) => {
                self.add_to_subst(substitution, &var.name, term_id);
            }
            ResolvedExpr::Call(_, call, args) => {
                // A primitive's arguments are variables, literals, or
                // primitives in proof normal form, so it binds nothing here.
                if let ResolvedCall::Primitive(_) = call {
                    return;
                }
                let Term::App(head, children) = self.term_dag.get(term_id) else {
                    panic!(
                        "expected function application term for call {}, got {:?}. Lifting assumes premises valid with respect to the program.",
                        call.name(),
                        self.term_dag.get(term_id)
                    );
                };
                if head != call.name() {
                    panic!(
                        "function call head mismatch: expected {}, got {head}",
                        call.name(),
                    );
                }

                if children.len() != args.len() {
                    panic!(
                        "function call arity mismatch for {}: expected {}, got {}",
                        call.name(),
                        args.len(),
                        children.len()
                    );
                }
                for (arg_expr, child_term) in args.iter().zip(children.iter()) {
                    self.unify_expr(arg_expr, *child_term, substitution);
                }
            }
        }
    }

    /// Given a proof that `t1 = c` and a child proof `a = b`, prove `t1 = c'`
    /// where every child of `c` equal to `a` is replaced by `b`, as a chain of
    /// positional [`Justification::Congr`] steps. Container rebuilds need
    /// this: they see elements in value order rather than the term form's
    /// canonical child order.
    ///
    /// The chain may be empty: distinct element *values* can share one term
    /// shape (a natural id and its dedup id), so the child proof's endpoints
    /// may coincide, and a prior rewrite whose lhs is that shared term already
    /// rewrote every occurrence.
    pub(super) fn expand_congr_all(&mut self, base_id: ProofId, child_id: ProofId) -> ProofId {
        let child_lhs = self.id_to_proof[child_id].lhs();
        let child_rhs = self.id_to_proof[child_id].rhs();
        let mut current = base_id;
        if child_lhs == child_rhs {
            return current;
        }
        current = self.congr_all_direct(current, child_id, child_lhs, child_rhs);
        self.congr_all_nested(current, child_id)
    }

    /// Whether `term` is an application with a registered container normalizer.
    fn is_container_term(&self, term: TermId) -> bool {
        matches!(self.term_dag.get(term), Term::App(head, _)
            if self.container_normalizers.contains_key(head))
    }

    /// Rewrite `child_lhs` to `child_rhs` at every direct child of `current`'s
    /// right-hand side.
    fn congr_all_direct(
        &mut self,
        base_id: ProofId,
        child_id: ProofId,
        child_lhs: TermId,
        child_rhs: TermId,
    ) -> ProofId {
        let mut current = base_id;
        loop {
            let lhs = self.id_to_proof[current].lhs();
            let rhs = self.id_to_proof[current].rhs();
            let Term::App(_, children) = self.term_dag.get(rhs) else {
                panic!("congr-all requires an application term. Lifting assumes valid proofs.");
            };
            let Some(child_index) = children.iter().position(|c| *c == child_lhs) else {
                break;
            };
            let new_rhs = self.replace_term_child(rhs, child_index, child_rhs);
            current = self.id_to_proof.push(Proof {
                proposition: Proposition::new(lhs, new_rhs),
                justification: Justification::Congr {
                    proof: current,
                    child_index,
                    child_proof: child_id,
                },
            });
        }
        current
    }

    /// Rewrite inside every container child of `current`'s right-hand side, then
    /// canonicalize that child and congruence it back into its parent.
    ///
    /// Recurses through containers and stops at eq-sort elements, matching what
    /// the value rebuild does (see `rebuild_container_value_rec`). A child's
    /// canonical form fixes its parent's element order, so it is normalized
    /// before the step that puts it back.
    fn congr_all_nested(&mut self, base_id: ProofId, child_id: ProofId) -> ProofId {
        let mut current = base_id;
        let mut child_index = 0;
        loop {
            let rhs = self.id_to_proof[current].rhs();
            let Term::App(_, children) = self.term_dag.get(rhs) else {
                return current;
            };
            let Some(nested) = children.get(child_index).copied() else {
                return current;
            };
            child_index += 1;
            if !self.is_container_term(nested) {
                continue;
            }
            // The reflexive base the nested rewrite stands on.
            let nested_base = self.id_to_proof.push(Proof {
                proposition: Proposition::new(nested, nested),
                justification: Justification::Proj {
                    proof: current,
                    child_index: child_index - 1,
                },
            });
            let rewritten = self.expand_congr_all(nested_base, child_id);
            let rewritten = self.normalize_step(rewritten);
            let new_nested = self.id_to_proof[rewritten].rhs();
            if new_nested == nested {
                continue;
            }
            let lhs = self.id_to_proof[current].lhs();
            let new_rhs = self.replace_term_child(rhs, child_index - 1, new_nested);
            current = self.id_to_proof.push(Proof {
                proposition: Proposition::new(lhs, new_rhs),
                justification: Justification::Congr {
                    proof: current,
                    child_index: child_index - 1,
                    child_proof: rewritten,
                },
            });
        }
    }

    /// `proof` followed by the canonicalization of its right-hand side, or
    /// `proof` unchanged when that container is already canonical.
    pub(super) fn normalize_step(&mut self, proof: ProofId) -> ProofId {
        let lhs = self.id_to_proof[proof].lhs();
        let rhs = self.id_to_proof[proof].rhs();
        let normalized = self.normalize_container(rhs);
        if normalized == rhs {
            return proof;
        }
        self.id_to_proof.push(Proof {
            proposition: Proposition::new(lhs, normalized),
            justification: Justification::ContainerNormalize { proof },
        })
    }

    /// A congruence step's middle-term check, the counterpart of the one
    /// [`ProofBuilder::trans`] makes: the child the step rewrites has to be the
    /// child it starts at. Panics otherwise.
    pub(super) fn assert_congr_starts_at_child(
        &self,
        base: TermId,
        child_index: usize,
        child: ProofId,
    ) {
        let child_lhs = self.id_to_proof[child].lhs();
        let base_child = match self.term_dag.get(base) {
            Term::App(_, children) => children.get(child_index).copied(),
            other => panic!("congruence requires an application term, got {other:?}"),
        };
        assert_eq!(
            base_child,
            Some(child_lhs),
            "congruence step {child_index} does not start at that child\n  base = {}\n  child lhs = {}",
            self.term_dag.to_string(base),
            self.term_dag.to_string(child_lhs),
        );
    }

    /// The projection indexes from `ancestor` to the first depth-first proper
    /// descendant equal to `target`, or `None` when no such descendant exists.
    pub(super) fn projection_path_to_descendant(
        &self,
        ancestor: TermId,
        target: TermId,
    ) -> Option<Vec<usize>> {
        let mut stack = vec![(ancestor, 0)];
        let mut path = Vec::new();
        let mut visited = HashSet::default();
        visited.insert(ancestor);
        while let Some(&(term, child_index)) = stack.last() {
            let child = match self.term_dag.get(term) {
                Term::App(_, children) => children.get(child_index).copied(),
                Term::Lit(_) | Term::Var(_) => None,
            };
            let Some(child) = child else {
                stack.pop();
                path.pop();
                continue;
            };

            stack.last_mut().unwrap().1 += 1;
            path.push(child_index);
            if child == target {
                return Some(path);
            }
            if visited.insert(child) && matches!(self.term_dag.get(child), Term::App(..)) {
                stack.push((child, 0));
            } else {
                path.pop();
            }
        }
        None
    }
}

#[cfg(test)]
mod synthesis_tests {
    use super::*;
    use crate::TermDag;
    use crate::util::IndexSet;
    use egglog_numeric_id::NumericId;

    #[test]
    fn rule_firing_keys_preserve_structural_sharing() {
        let mut store = ProofBuilder::new(ProofStore::new(
            TermDag::default(),
            HashMap::default(),
            HashSet::default(),
        ));
        let term = store.store.term_dag.app("A".into(), vec![]);
        let premise = Proof {
            proposition: Proposition::new(term, term),
            justification: Justification::Fiat,
        };
        let left = store.store.id_to_proof.push(premise.clone());
        let right = store.store.id_to_proof.push(premise);
        let cases = [
            ("rule".to_owned(), 0, vec![left, right]),
            // Equal contents from distinct allocations must still share.
            (["ru", "le"].concat(), 0, vec![left, right]),
            ("rule".to_owned(), 1, vec![left, right]),
            ("rule".to_owned(), 0, vec![right, left]),
            ("other".to_owned(), 0, vec![left, right]),
            ("rule".to_owned(), 0, vec![left]),
            ("rule".to_owned(), 0, vec![left, left]),
            ("rule".to_owned(), 0, vec![]),
        ];
        let mut old_keys = IndexSet::default();
        for (name, column, premises) in &cases {
            let (old_index, _) = old_keys.insert_full((name.clone(), *column, premises.clone()));
            let firing = store.rule_firing(name, premises);
            let id = store.push_shared_proof(
                SynthKey::Rule(firing, *column),
                Proof {
                    proposition: Proposition::new(term, term),
                    justification: Justification::Rule {
                        name: name.clone(),
                        premise_proofs: premises.clone(),
                        substitution: IndexMap::default(),
                    },
                },
            );
            assert_eq!(id.index(), old_index + 2);
        }

        assert_eq!(store.store.id_to_proof.n_ids(), old_keys.len() + 2);
        let cloned = store.store.clone();
        assert_eq!(cloned.id_to_proof, store.store.id_to_proof);
        assert_eq!(cloned.term_dag, store.store.term_dag);
    }
}
