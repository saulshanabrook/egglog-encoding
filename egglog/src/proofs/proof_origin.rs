//! Report where the source program states the head conclusions of a proof.

use super::congruence_lifting::rules_by_name;
use super::proof_checker::gather_global_actions;
use super::proof_format::{HeadConclusion, Justification, ProofId, ProofStore, RecordedProofs};
use super::proof_head::HeadPlan;
use crate::{
    EGraph,
    ast::{ResolvedAction, ResolvedNCommand, ResolvedRule},
    util::HashMap,
};
use std::slice::from_ref;

/// Where the source program states a head conclusion. All references are
/// valid only during the visitor call; the proof store retains no positions.
pub enum ProofOrigin<'a> {
    /// A term built by a global action. `path` starts with its original operand
    /// index, followed by child indices. An empty path denotes a `set` row.
    GlobalTerm {
        program: &'a [ResolvedNCommand],
        action: usize,
        path: &'a [usize],
    },
    /// A top-level union, optionally read in reverse operand order.
    GlobalUnion {
        program: &'a [ResolvedNCommand],
        action: usize,
        swapped: bool,
    },
    /// A rule-head conclusion, at an action and operand path in the original head.
    Rule {
        program: &'a [ResolvedNCommand],
        rule: &'a ResolvedRule,
        action: usize,
        path: &'a [usize],
    },
}

/// Receives the source position of each head conclusion a set of proofs
/// depends on, once those proofs are complete. Global inputs follow action
/// order and precede rule heads; rule conclusions follow proof-ID order.
pub type ProofVisitor<'a> = dyn FnMut(&ProofStore, ProofId, ProofOrigin<'_>) + 'a;

impl RecordedProofs {
    /// Return the unchecked, unsimplified proofs in root order, visiting the
    /// source positions of their head conclusions. `graph` must preserve the
    /// command-history prefix at capture.
    pub fn lift_with_visitor(
        &self,
        graph: &EGraph,
        visit: &mut ProofVisitor<'_>,
    ) -> (ProofStore, Vec<ProofId>) {
        visit_origins(
            self.checking_program(graph),
            &self.store,
            &self.conclusions,
            visit,
        );
        (self.store.clone(), self.roots.clone())
    }
}

/// Report where `program` states each of `conclusions`, a result of
/// [`ProofBuilder::conclusions`](super::proof_builder::ProofBuilder::conclusions)
/// for proofs in `store`.
pub(super) fn visit_origins(
    program: &[ResolvedNCommand],
    store: &ProofStore,
    conclusions: &[(ProofId, HeadConclusion)],
    visit: &mut ProofVisitor<'_>,
) {
    let actions: Vec<_> = gather_global_actions(program).collect();
    let rules = rules_by_name(program);
    // The generated local names affect only the plan, never the position.
    let plan = |actions: &[ResolvedAction]| {
        let mut minted = 0usize;
        HeadPlan::new(actions, &mut || {
            minted += 1;
            format!("@union-operand-{minted}")
        })
    };
    let mut action_plans: HashMap<usize, HeadPlan> = HashMap::default();
    let mut rule_plans: HashMap<&str, HeadPlan> = HashMap::default();
    for &(proof, conclusion) in conclusions {
        match conclusion {
            HeadConclusion::Action {
                action,
                union: Some(swapped),
                ..
            } => visit(
                store,
                proof,
                ProofOrigin::GlobalUnion {
                    program,
                    action,
                    swapped,
                },
            ),
            HeadConclusion::Action {
                action,
                column,
                union: None,
            } => {
                let source = from_ref(actions[action]);
                let (_, path) = action_plans
                    .entry(action)
                    .or_insert_with(|| plan(source))
                    .source_position(column, source);
                visit(
                    store,
                    proof,
                    ProofOrigin::GlobalTerm {
                        program,
                        action,
                        path: &path,
                    },
                );
            }
            HeadConclusion::Rule { column } => {
                let Justification::Rule { name, .. } = store.get(proof).justification() else {
                    unreachable!("a rule head's conclusion has a rule justification");
                };
                let rule = rules[name.as_str()];
                let (action, path) = rule_plans
                    .entry(rule.name.as_str())
                    .or_insert_with(|| plan(&rule.head.0))
                    .source_position(column, &rule.head.0);
                visit(
                    store,
                    proof,
                    ProofOrigin::Rule {
                        program,
                        rule,
                        action,
                        path: &path,
                    },
                );
            }
        }
    }
}
