//! Report where the source program states the head conclusions of a proof.

use super::proof_checker::evaluated_operands;
use super::proof_format::{HeadConclusion, Justification, ProofId, ProofStore, RecordedProofs};
use crate::passes::congruence::head::HeadPlan;
use crate::passes::construct_into::construct_into;
use crate::passes::flatten::{Source, flat_actions, flat_rule};
use crate::passes::{FIRST_LIFTED, Lowered, Pass};
use crate::{
    EGraph,
    ast::{ResolvedAction, ResolvedActions, ResolvedNCommand, ResolvedRule},
    util::HashMap,
};

/// Where the source program states a head conclusion. All references are
/// valid only during the visitor call; the proof store retains no positions.
pub enum ProofOrigin<'a> {
    /// A term built by a global action, by its index among the actions of
    /// `program`. `path` starts with its original operand index, followed by
    /// child indices. An empty path denotes a `set` row.
    GlobalTerm {
        program: &'a [ResolvedNCommand],
        action: usize,
        path: &'a [usize],
    },
    /// A term built by an operand of a top-level `extract`, the command at
    /// index `command` of `program`. `path` starts with the operand's index,
    /// followed by child indices.
    ExtractTerm {
        program: &'a [ResolvedNCommand],
        command: usize,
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

/// An action list as congruence lowering takes it, and where the list as
/// written states each of its actions.
struct Head {
    plan: HeadPlan,
    sources: Vec<Source>,
}

impl Head {
    /// `flat` is the action list after flattening, and `sources` where the
    /// list as written states each of its actions. Construct-into moves
    /// actions without changing what they state.
    fn new(flat: &ResolvedActions, sources: &[Source]) -> Self {
        let (actions, origins) = construct_into(flat);
        let origins = origins.into_iter();
        Self {
            plan: HeadPlan::new(actions.0),
            sources: origins.map(|origin| sources[origin].clone()).collect(),
        }
    }

    /// Where the list as written states the conclusion at `column`.
    fn source(&self, column: usize) -> &Source {
        &self.sources[self.plan.action_at(column)]
    }
}

/// Where a program states one of the actions it runs at its top level.
#[derive(Clone, Copy)]
enum Site {
    /// A top-level action, by its index among them.
    Action(usize),
    /// An operand an `extract` evaluates: the command's index in the
    /// program, and the operand's index.
    Operand { command: usize, operand: usize },
}

/// Where `program` states each action it runs at its top level, in order:
/// its top-level actions and the operands its `extract`s evaluate.
fn sites(program: &[ResolvedNCommand]) -> Vec<Site> {
    let mut sites = Vec::new();
    let mut actions = 0;
    for (command, item) in program.iter().enumerate() {
        match item {
            ResolvedNCommand::CoreAction(_) => {
                sites.push(Site::Action(actions));
                actions += 1;
            }
            ResolvedNCommand::Extract(_, expr, variants) => {
                let operands = evaluated_operands(expr, variants);
                sites.extend(operands.map(|(operand, _)| Site::Operand { command, operand }));
            }
            _ => {}
        }
    }
    sites
}

/// The head congruence lowering takes for the top-level action at `index`,
/// which `program` states at `site`.
fn action_head(lowered: &Lowered, index: usize, site: Site) -> Option<Head> {
    let written = lowered.action(Pass::GlobalLowering, index)?;
    let taken = lowered.action(Pass::Flattening, index)?;
    let (flat, mut sources) = flat_actions(&ResolvedActions::new(taken.to_vec()));
    // A global's binding became a `set` of its row, whose value is the
    // second operand. The binding's is the first, and an `extract`'s is the
    // operand the binding was made for.
    if matches!(written, [ResolvedAction::Let(..)]) {
        let value = match site {
            Site::Action(_) => 0,
            Site::Operand { operand, .. } => operand,
        };
        for (_, path) in &mut sources {
            path.iter_mut().take(1).for_each(|operand| *operand = value);
        }
    }
    Some(Head::new(&flat, &sources))
}

/// The head congruence lowering takes for the rule named `name`.
fn rule_head(lowered: &Lowered, name: &str) -> Option<Head> {
    let (flat, sources) = flat_rule(lowered.rule(Pass::Flattening, name)?);
    Some(Head::new(&flat.head, &sources))
}

/// Report where `program` states each of `conclusions`, a result of
/// [`ProofBuilder::conclusions`](super::proof_builder::ProofBuilder::conclusions)
/// for proofs in `store`. `lowered` is `program` as each pass takes it.
pub(super) fn visit_origins(
    program: &[ResolvedNCommand],
    lowered: &Lowered,
    store: &ProofStore,
    conclusions: &[(ProofId, HeadConclusion)],
    visit: &mut ProofVisitor<'_>,
) {
    let mut actions: HashMap<usize, Head> = HashMap::default();
    let mut rules: HashMap<&str, Head> = HashMap::default();
    let mut stated = None;
    for &(proof, conclusion) in conclusions {
        match conclusion {
            HeadConclusion::Action {
                action,
                column,
                union,
            } => {
                let site = stated.get_or_insert_with(|| sites(program))[action];
                let origin = match (site, union) {
                    (Site::Action(action), Some(swapped)) => ProofOrigin::GlobalUnion {
                        program,
                        action,
                        swapped,
                    },
                    (Site::Operand { .. }, Some(_)) => {
                        unreachable!("an operand of an `extract` is no union")
                    }
                    (_, None) => {
                        let head = actions.entry(action).or_insert_with(|| {
                            let head = action_head(lowered, action, site);
                            head.expect("a conclusion names an action")
                        });
                        let (_, path) = head.source(column);
                        match site {
                            Site::Action(action) => ProofOrigin::GlobalTerm {
                                program,
                                action,
                                path,
                            },
                            Site::Operand { command, .. } => ProofOrigin::ExtractTerm {
                                program,
                                command,
                                path,
                            },
                        }
                    }
                };
                visit(store, proof, origin);
            }
            HeadConclusion::Rule { column } => {
                let Justification::Rule { name, .. } = store.get(proof).justification() else {
                    unreachable!("a rule head's conclusion has a rule justification");
                };
                let rule = lowered.rule(FIRST_LIFTED, name);
                let rule = rule.expect("a proof names a rule");
                let head = rules.entry(rule.name.as_str()).or_insert_with(|| {
                    let head = rule_head(lowered, name);
                    head.expect("the rule is lowered")
                });
                let (action, path) = head.source(column);
                visit(
                    store,
                    proof,
                    ProofOrigin::Rule {
                        program,
                        rule,
                        action: *action,
                        path,
                    },
                );
            }
        }
    }
}
