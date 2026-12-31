//! Report where the source program states the head conclusions of a proof.

use super::proof_format::{HeadConclusion, Justification, ProofId, ProofStore, RecordedProofs};
use crate::passes::Lowered;
use crate::passes::congruence::head::HeadPlan;
use crate::{
    EGraph,
    ast::{ResolvedNCommand, ResolvedRule},
    util::HashMap,
};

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
        let program = self.checking_program(graph);
        let lowered = Lowered::new(program);
        visit_origins(program, &lowered, &self.store, &self.conclusions, visit);
        (self.store.clone(), self.roots.clone())
    }
}

/// Report where `program` states each of `conclusions`, a result of
/// [`ProofBuilder::conclusions`](super::proof_builder::ProofBuilder::conclusions)
/// for proofs in `store`. `lowered` is `program` as congruence lowering took
/// it.
pub(super) fn visit_origins(
    program: &[ResolvedNCommand],
    lowered: &Lowered,
    store: &ProofStore,
    conclusions: &[(ProofId, HeadConclusion)],
    visit: &mut ProofVisitor<'_>,
) {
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
                let plan = action_plans.entry(action).or_insert_with(|| {
                    let actions = lowered.action(action);
                    HeadPlan::new(actions.expect("a conclusion names an action").0.clone())
                });
                let path = lowered.action_path(action, plan.action_at(column));
                visit(
                    store,
                    proof,
                    ProofOrigin::GlobalTerm {
                        program,
                        action,
                        path: &path.expect("the plan's actions have sources"),
                    },
                );
            }
            HeadConclusion::Rule { column } => {
                let Justification::Rule { name, .. } = store.get(proof).justification() else {
                    unreachable!("a rule head's conclusion has a rule justification");
                };
                let rule: &ResolvedRule = lowered.source_rule(name).expect("a proof names a rule");
                let plan = rule_plans.entry(rule.name.as_str()).or_insert_with(|| {
                    let lowered = lowered.rule(name).expect("the rule is lowered");
                    HeadPlan::new(lowered.head.0.clone())
                });
                let source = lowered.rule_source(name, plan.action_at(column));
                let (action, path) = source.expect("the plan's actions have sources");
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
