#![doc = include_str!("congruence_lifting.md")]

use super::{
    flatten::flat_body,
    ground::fail,
    proof_checker::{
        ProofCheckError, eval_expr, eval_merge_expr, gather_global_actions,
        is_container_side_condition,
    },
    proof_encoding_helpers::{body_expr_index, body_exprs, holds_sort, recomputable_premises},
    proof_extractor::RootExtractor,
    proof_format::{
        HeadConclusion, Justification, Proof, ProofId, ProofStore, Proposition, RecordedProofs,
    },
    proof_head::{Firing, HeadPlan, HeadWalk, sym},
    provenance::ActionList,
    provenance_extraction::{Derivation, Derivations},
};
use crate::{
    ArcSort, EGraph, Error, ResolvedCall, Term, TermDag, TermId,
    ast::{
        Expr, FunctionSubtype, GenericAction, Literal, ResolvedAction, ResolvedExpr, ResolvedFact,
        ResolvedFunctionDecl, ResolvedNCommand, ResolvedRule,
    },
    congruence::Origin,
    util::{HEntry, HashMap, HashSet, IEntry, IndexMap},
};
use std::rc::Rc;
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

/// True iff `fact` is a custom-function application fact `(= (f args) v)`, for
/// which the checker's proof normal form expects a *reflexive* premise proof.
/// Constructor and plain equality facts are excluded. Proof normal form always
/// writes the call on the left (see [`crate::proofs::proof_normal_form`]).
fn is_custom_func_fact(fact: &ResolvedFact) -> bool {
    let call = match fact {
        ResolvedFact::Eq(_, ResolvedExpr::Call(_, c, _), ResolvedExpr::Var(..)) => c,
        _ => return false,
    };
    matches!(call, ResolvedCall::Func(ft) if ft.subtype == FunctionSubtype::Custom)
}

/// Evaluate top-level let definitions in declaration order.
pub(in crate::proofs) fn global_bindings(
    program: &[ResolvedNCommand],
    dag: &mut TermDag,
) -> Result<HashMap<String, TermId>, ProofCheckError> {
    let mut bindings = HashMap::default();
    for command in program {
        if let ResolvedNCommand::CoreAction(GenericAction::Let(_, var, expr)) = command {
            let term = eval_expr("global_action", expr, dag, &bindings)?;
            bindings.insert(var.name.clone(), term);
        }
    }
    Ok(bindings)
}

/// Hash-consing state for one proof arena, discarded after lifting.
/// The maps travel together: firing IDs occur only in this synthesis memo.
#[derive(Default)]
pub(crate) struct Synthesis {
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

/// Pair one proof arena with its temporary construction memo. Neither the
/// memo nor its compact IDs enter proofs.
pub(crate) struct ProofBuilder<'a> {
    pub(super) store: &'a mut ProofStore,
    pub(super) synthesis: &'a mut Synthesis,
}

impl ProofBuilder<'_> {
    /// Carry argument equalities through an evaluated container primitive.
    /// Its term form can reorder, flatten, or drop arguments, so rewriting uses
    /// element terms rather than the primitive's argument positions.
    pub(super) fn primitive_result(
        &mut self,
        own: ProofId,
        arguments: Vec<(usize, ProofId)>,
    ) -> ProofId {
        fn elements(
            builder: &mut ProofBuilder<'_>,
            proof: ProofId,
            reverse: bool,
            out: &mut Vec<ProofId>,
        ) {
            let proposition = &builder.store.get(proof).proposition;
            if proposition.lhs() == proposition.rhs() {
                return;
            }
            if !builder.store.is_container_term(proposition.lhs()) {
                out.push(if reverse { sym(builder, proof) } else { proof });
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

    /// Add a proof, sharing one node per distinct `key`. Otherwise a subproof
    /// reached along several paths becomes a fresh copy per path, and the
    /// proof unfolds into a tree.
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

    /// Intern the old structural rule key once for all columns of a firing.
    /// Names compare by string contents and premises by their order and IDs.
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

    /// The reflexive fiat a [`recomputable_premises`] fact's premise is, over the
    /// base value the fact evaluates to under `substitution`. Shared, so the rows
    /// of one firing name the same premise.
    fn recomputed_premise(
        &mut self,
        rule_name: &str,
        fact: &ResolvedFact,
        substitution: &IndexMap<String, TermId>,
    ) -> ProofId {
        let bindings: HashMap<String, TermId> = substitution
            .iter()
            .map(|(var, term)| (var.clone(), *term))
            .collect();
        let eval = |store: &mut Self, expr: &ResolvedExpr| {
            eval_expr(rule_name, expr, &mut store.store.term_dag, &bindings).ok()
        };
        let (lhs, rhs) = match fact {
            ResolvedFact::Fact(expr) => {
                let term = eval(self, expr).unwrap_or_else(|| {
                    panic!("rule {rule_name}: premise-free fact {fact} does not evaluate")
                });
                (term, term)
            }
            // Only one side need evaluate: the other is a variable this premise
            // binds, so it states the same term.
            ResolvedFact::Eq(_, lhs, rhs) => match (eval(self, lhs), eval(self, rhs)) {
                (Some(lhs), Some(rhs)) => (lhs, rhs),
                (Some(term), None) | (None, Some(term)) => (term, term),
                (None, None) => {
                    panic!("rule {rule_name}: premise-free fact {fact} has no evaluable side")
                }
            },
        };
        self.fiat(lhs, rhs)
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

#[derive(PartialEq, Eq, Hash)]
enum WalkKey {
    Rule(String, Vec<ProofId>),
    Action(usize),
}

/// The rows a head's actions looked up, which replaying the head needs.
#[derive(Default)]
struct HeadEvidence {
    /// The view row each interned term found, in the order the head builds
    /// the terms.
    bridges: Vec<ProofId>,
    /// The row binding each global the head reads, by the global's name.
    globals: Vec<(String, ProofId)>,
}

impl HeadEvidence {
    /// A supply of the bridges after the first `taken`, for [`Firing::new`].
    fn bridges_after<'e>(
        &'e self,
        taken: usize,
    ) -> Box<dyn FnMut(&mut ProofBuilder<'_>, ProofId) -> Option<ProofId> + 'e> {
        let mut rest = self.bridges.iter().copied().skip(taken);
        Box::new(move |_, _| rest.next())
    }

    /// Each global's connector, from its term as written to the row binding it.
    fn connectors(&self, proofs: &mut ProofBuilder<'_>) -> HashMap<String, ProofId> {
        self.globals
            .iter()
            .map(|(name, proof)| (name.clone(), proofs.sym(*proof)))
            .collect()
    }
}

/// A rule's body after flattening, and which of its facts need no premise
/// (see [`recomputable_premises`]).
struct FlatBody {
    facts: Vec<ResolvedFact>,
    recomputable: Vec<bool>,
}

/// The rules of `program` by name.
pub(super) fn rules_by_name(program: &[ResolvedNCommand]) -> HashMap<&str, &ResolvedRule> {
    let mut rules = HashMap::default();
    for command in program {
        if let ResolvedNCommand::NormRule { rule } = command {
            rules.entry(rule.name.as_str()).or_insert(rule);
        }
    }
    rules
}

/// Lift derivations of a lowered program to proofs about `source` with its
/// queries flattened. `source` is the program before flattening, global
/// lowering, and congruence lowering.
///
/// `lists` are the lowered program's recorded action lists, `origins` says
/// what a firing of each means, `globals` gives the term `source` binds each
/// global to, and `graph` ran the lowered program. Returns the proof of each
/// derivation, in order.
pub(super) fn lift(
    graph: &EGraph,
    source: &[ResolvedNCommand],
    lists: &[ActionList],
    origins: &[Option<Origin>],
    globals: &HashMap<String, TermId>,
    derivations: &Derivations,
    proofs: &mut ProofBuilder<'_>,
) -> Result<Vec<ProofId>, Error> {
    let mut lifter = Lifter {
        graph,
        lists,
        origins,
        globals,
        derivations,
        lifted: Vec::with_capacity(derivations.nodes.len()),
        rules: rules_by_name(source),
        functions: source
            .iter()
            .filter_map(|command| match command {
                ResolvedNCommand::Function(function) => Some((function.name.as_str(), function)),
                _ => None,
            })
            .collect(),
        actions: gather_global_actions(source).collect(),
        plans: HashMap::default(),
        bodies: HashMap::default(),
        walks: HashMap::default(),
    };
    for node in &derivations.nodes {
        let proof = lifter.node(proofs, node)?;
        lifter.lifted.push(proof);
    }
    Ok(lifter.lifted)
}

struct Lifter<'a> {
    graph: &'a EGraph,
    lists: &'a [ActionList],
    origins: &'a [Option<Origin>],
    globals: &'a HashMap<String, TermId>,
    derivations: &'a Derivations,
    /// The proof of each derivation lifted so far.
    lifted: Vec<ProofId>,
    rules: HashMap<&'a str, &'a ResolvedRule>,
    functions: HashMap<&'a str, &'a ResolvedFunctionDecl>,
    actions: Vec<&'a ResolvedAction>,
    /// The plan of the source head each action list lowers, by the list's
    /// number.
    plans: HashMap<usize, Rc<HeadPlan>>,
    bodies: HashMap<&'a str, Rc<FlatBody>>,
    /// The furthest replay of each firing, shared by all its proof columns.
    walks: HashMap<WalkKey, HeadWalk>,
}

impl<'a> Lifter<'a> {
    /// The proof of the row `node` derives. Its premises are already lifted.
    fn node(&mut self, proofs: &mut ProofBuilder<'_>, node: &Derivation) -> Result<ProofId, Error> {
        let list = &self.lists[node.list];
        let origins = self.origins;
        let origin = origins[node.list]
            .as_ref()
            .ok_or_else(|| fail("a recorded write proves no equality"))?;
        match origin {
            Origin::Compress => {
                let [first, second] = self.two_premises(node)?;
                Ok(proofs.trans(first, second))
            }
            Origin::Rebuild { function, columns } => {
                self.rebuild(proofs, node, list, function, columns)
            }
            Origin::ParentCollision => self.collision(proofs, node, true),
            Origin::ViewCollision => self.collision(proofs, node, false),
            Origin::Merge(function) => self.merge(proofs, node, list, function),
            Origin::Rule { name, body } => self.rule(proofs, node, list, name, body),
            Origin::Action(action) => self.action(proofs, node, list, *action),
        }
    }

    /// The table holding the row `node` derives.
    fn table(&self, node: &Derivation) -> &'a str {
        &self.lists[node.list].writes[node.write].table
    }

    /// The proofs of the first two rows `node` read.
    fn two_premises(&self, node: &Derivation) -> Result<[ProofId; 2], Error> {
        let mut premises = node.premises.iter().flatten().map(|id| self.lifted[id.0]);
        match (premises.next(), premises.next()) {
            (Some(first), Some(second)) => Ok([first, second]),
            _ => Err(fail("a recorded write read fewer than two rows")),
        }
    }

    /// One term's two rows were merged: `hi` was displaced and `lo` kept.
    fn collision(
        &mut self,
        proofs: &mut ProofBuilder<'_>,
        node: &Derivation,
        parent: bool,
    ) -> Result<ProofId, Error> {
        if node.write > 0 {
            return Err(fail("a collision keeps one of its rows"));
        }
        let [old, new] = self.two_premises(node)?;
        let (hi, lo) = if node.swapped { (new, old) } else { (old, new) };
        Ok(if parent {
            let back = proofs.sym(hi);
            proofs.trans(back, lo)
        } else {
            let back = proofs.sym(lo);
            proofs.trans(hi, back)
        })
    }

    /// A row of `function` was rewritten over the representatives of `columns`.
    fn rebuild(
        &mut self,
        proofs: &mut ProofBuilder<'_>,
        node: &Derivation,
        list: &ActionList,
        function: &String,
        columns: &[usize],
    ) -> Result<ProofId, Error> {
        let graph = self.graph;
        let derivations = self.derivations;
        let read: Vec<(&Derivation, ProofId)> = node
            .premises
            .iter()
            .flatten()
            .map(|id| (&derivations.nodes[id.0], self.lifted[id.0]))
            .collect();
        let (_, mut proof) = read
            .iter()
            .copied()
            .find(|(row, _)| self.table(row) == function)
            .ok_or_else(|| fail("rebuilding has no previous view row"))?;
        let view = &graph.functions[function];
        let output = view.func_type.input.len();
        let canonicalized = list.reads.len() > list.matches;
        for (position, &column) in columns.iter().enumerate() {
            let ty = view
                .func_type
                .input
                .iter()
                .chain(&view.func_type.outputs)
                .nth(column)
                .unwrap();
            let step = if ty.is_eq_container_sort() {
                let mut step = proofs.push_projection(proof, column);
                for &(row, leaf) in &read {
                    if graph
                        .proof_state
                        .uf_parent
                        .values()
                        .any(|table| table == self.table(row))
                    {
                        step = proofs.store.expand_congr_all(step, leaf);
                    }
                }
                proofs.normalize(step)
            } else if canonicalized {
                // The actions looked each column up; an unchanged one
                // has no premise.
                match node.premises[list.matches + position] {
                    Some(parent) => self.lifted[parent.0],
                    None => continue,
                }
            } else {
                // The query matched the column's parent row.
                read.get(1)
                    .map(|(_, proof)| *proof)
                    .ok_or_else(|| fail("rebuilding has no equality for its column"))?
            };
            proof = if column == output && view.decl.role.is_constructor_view() {
                let back = proofs.sym(step);
                proofs.trans(back, proof)
            } else {
                proofs.congr(proof, column, step)
            };
        }
        Ok(proof)
    }

    /// The merge expression of `function` ran on two colliding rows.
    fn merge(
        &mut self,
        proofs: &mut ProofBuilder<'_>,
        node: &Derivation,
        list: &ActionList,
        function: &String,
    ) -> Result<ProofId, Error> {
        let globals = self.globals;
        let expression = &self
            .functions
            .get(function.as_str())
            .and_then(|function| function.merge.as_ref())
            .ok_or_else(|| fail(format!("no source merge for {function}")))?
            .result;
        let plan = self.plan(
            node.list,
            &[ResolvedAction::Expr(expression.span(), expression.clone())],
        );
        // The merge expression wrote the row unless it is the function's own.
        let column = if self.table(node) == function {
            None
        } else {
            Some(column(&plan, node)?)
        };
        let evidence = self.evidence(node, list, 2)?;
        let [old, new] = self.two_premises(node)?;
        let old = reflexive_at_rhs(proofs, old);
        let new = reflexive_at_rhs(proofs, new);
        let (head, mut inputs, old_value, new_value) = merge_premise_view(proofs, old, new);
        let mut bindings = globals.clone();
        bindings.insert("old".into(), old_value);
        bindings.insert("new".into(), new_value);
        let mut firing = Firing::new(
            function,
            &plan,
            bindings,
            Vec::new(),
            IndexMap::default(),
            evidence.bridges_after(0),
        );
        firing.merge(function.clone(), old, new);
        firing.connectors(evidence.connectors(proofs));
        if let Some(column) = column {
            return Ok(firing.column(proofs, column));
        }
        let connector = firing.result(proofs);
        let (value, _) = eval_merge_expr(
            &mut proofs.store.term_dag,
            expression,
            globals,
            old_value,
            new_value,
        )
        .expect("a supported merge has a source interpretation");
        let output = inputs.len();
        inputs.push(value);
        let term = proofs.store.term_dag.app(head, inputs);
        let own = proofs.store.id_to_proof.push(Proof {
            proposition: Proposition::new(term, term),
            justification: Justification::MergeFn {
                function: function.clone(),
                old_proof: old,
                new_proof: new,
            },
        });
        Ok(match connector {
            Some(connector) => proofs.congr(own, output, connector),
            None => own,
        })
    }

    /// The source rule `name` fired, matching `body`, its lowered query.
    fn rule(
        &mut self,
        proofs: &mut ProofBuilder<'_>,
        node: &Derivation,
        list: &ActionList,
        name: &str,
        body: &[ResolvedFact],
    ) -> Result<ProofId, Error> {
        let globals = self.globals;
        let rule = self
            .rules
            .get(name)
            .copied()
            .ok_or_else(|| fail(format!("no source rule {name}")))?;
        let plan = self.plan(node.list, &rule.head.0);
        let column = column(&plan, node)?;
        let flat = self.flat_body(rule);
        let matched = self.matched(proofs, rule, &flat, body, node, list)?;
        let (premises, substitution) = rule_premises(proofs, rule, &flat, &matched)?;
        let evidence = self.evidence(node, list, list.matches)?;

        // This row carries on the walk the last row of the same firing left
        // off at, which brings the bindings that row seeded it with.
        let key = WalkKey::Rule(name.to_owned(), premises.clone());
        let carried = self.walks.remove(&key);
        let bindings = match &carried {
            Some(_) => HashMap::default(),
            None => {
                // Keep only the globals this head reads, rather than copying
                // every program global into every firing.
                let mut bindings = HashMap::default();
                rule.head.visit_vars(&mut |_, var| {
                    if let Some(&term) = globals.get(&var.name) {
                        bindings.insert(var.name.clone(), term);
                    }
                });
                bindings.extend(substitution.iter().map(|(var, term)| (var.clone(), *term)));
                bindings
            }
        };
        // A global's value is in every substitution, so recording it in the
        // proof would only repeat the program.
        let mut recorded = substitution;
        recorded.retain(|var, _term| !globals.contains_key(var));
        let taken = carried.as_ref().map_or(0, HeadWalk::bridges_taken);
        let mut firing = Firing::new(
            &rule.name,
            &plan,
            bindings,
            premises,
            recorded,
            evidence.bridges_after(taken),
        );
        if let Some(walk) = carried {
            firing.carry_on(walk);
        }
        firing.connectors(evidence.connectors(proofs));
        let proof = firing.column(proofs, column);
        self.walks.insert(key, firing.into_walk());
        Ok(proof)
    }

    /// The top-level action at index `action` ran.
    fn action(
        &mut self,
        proofs: &mut ProofBuilder<'_>,
        node: &Derivation,
        list: &ActionList,
        action: usize,
    ) -> Result<ProofId, Error> {
        let globals = self.globals;
        let source = self
            .actions
            .get(action)
            .copied()
            .ok_or_else(|| fail(format!("no source action {action}")))?;
        let plan = self.plan(node.list, from_ref(source));
        // A row of a global's table holds the value the action binds.
        let column = if self.graph.functions[self.table(node)].decl.role.is_global() {
            None
        } else {
            Some(column(&plan, node)?)
        };
        let evidence = self.evidence(node, list, 0)?;
        let key = WalkKey::Action(action);
        let carried = self.walks.remove(&key);
        let mut bindings = HashMap::default();
        if carried.is_none() {
            for action in &plan.lowering.actions {
                action.visit_vars(&mut |_, var| {
                    if let Some(&term) = globals.get(&var.name) {
                        bindings.insert(var.name.clone(), term);
                    }
                });
            }
        }
        let taken = carried.as_ref().map_or(0, HeadWalk::bridges_taken);
        let mut firing = Firing::global(action, &plan, bindings, evidence.bridges_after(taken));
        if let Some(walk) = carried {
            firing.carry_on(walk);
        }
        firing.connectors(evidence.connectors(proofs));
        let proof = match column {
            Some(column) => firing.column(proofs, column),
            None => firing.binding(proofs),
        };
        self.walks.insert(key, firing.into_walk());
        Ok(proof)
    }

    /// The plan of `actions`, the source head the action list `list` lowers.
    fn plan(&mut self, list: usize, actions: &[ResolvedAction]) -> Rc<HeadPlan> {
        if let Some(plan) = self.plans.get(&list) {
            return plan.clone();
        }
        // The generated local names affect only the plan, never the proof.
        let mut minted = 0usize;
        let plan = Rc::new(HeadPlan::new(actions, &mut || {
            minted += 1;
            format!("@union-operand-{minted}")
        }));
        self.plans.insert(list, plan.clone());
        plan
    }

    fn flat_body(&mut self, rule: &'a ResolvedRule) -> Rc<FlatBody> {
        let globals = self.globals;
        self.bodies
            .entry(rule.name.as_str())
            .or_insert_with(|| {
                let facts = flat_body(rule);
                let recomputable = recomputable_premises(&facts, &|var| globals.contains_key(var));
                Rc::new(FlatBody {
                    facts,
                    recomputable,
                })
            })
            .clone()
    }

    /// The global bindings a firing read, and its other premises from
    /// position `count` on.
    fn evidence(
        &self,
        node: &Derivation,
        list: &ActionList,
        count: usize,
    ) -> Result<HeadEvidence, Error> {
        let mut evidence = HeadEvidence::default();
        for (index, premise) in node.premises.iter().enumerate() {
            let Some(premise) = premise else {
                continue;
            };
            let proof = self.lifted[premise.0];
            let read = list.reads.get(index).filter(|_| index < node.reads);
            if let Some(read) = read
                && self.graph.functions[&read.table].decl.role.is_global()
            {
                let Some(Expr::Lit(_, Literal::String(name))) = read.row.first() else {
                    return Err(fail("a global is read by a computed name"));
                };
                evidence.globals.push((name.clone(), proof));
            } else if index >= count {
                evidence.bridges.push(proof);
            }
        }
        Ok(evidence)
    }

    /// The plain value a firing matched in `column`, as a term that needs no
    /// proof. `None` for sorts whose values are equality classes.
    fn value_witness(
        &mut self,
        proofs: &mut ProofBuilder<'_>,
        node: &Derivation,
        list: &ActionList,
        column: &Expr,
        sort: &ArcSort,
    ) -> Option<ProofId> {
        if sort.is_eq_sort() || sort.is_eq_container_sort() {
            return None;
        }
        let term = match column {
            Expr::Lit(_, literal) => proofs.store.term_dag.lit(literal.clone()),
            Expr::Var(_, name) => {
                let position = list
                    .vars
                    .iter()
                    .position(|var| var == name)
                    .expect("a firing records the plain values its query binds");
                RootExtractor::new()
                    .extract(
                        self.graph,
                        &mut proofs.store.term_dag,
                        node.vars[position],
                        sort,
                    )
                    .expect("base values and base containers reconstruct without equality lookup")
            }
            Expr::Call(..) => unreachable!("lowered query atoms are flat"),
        };
        Some(proofs.fiat(term, term))
    }

    /// The proof of each fact of `flat`, `rule`'s flat body, that lifting
    /// does not recompute, from the rows a firing matched. `body` is the
    /// query congruence lowering received for the rule: `flat` with its
    /// global references lowered.
    fn matched(
        &mut self,
        proofs: &mut ProofBuilder<'_>,
        rule: &'a ResolvedRule,
        flat: &FlatBody,
        body: &[ResolvedFact],
        node: &Derivation,
        list: &ActionList,
    ) -> Result<Vec<ProofId>, Error> {
        let mut calls = HashMap::default();
        let mut anchors: HashMap<String, ProofId> = HashMap::default();
        let mut consumed = 0;
        let mut outputs = HashMap::default();
        fn collect<'e>(expr: &'e ResolvedExpr, calls: &mut Vec<&'e ResolvedExpr>) {
            if let ResolvedExpr::Call(_, call, args) = expr {
                for arg in args {
                    collect(arg, calls);
                }
                if matches!(call, ResolvedCall::Func(_)) {
                    calls.push(expr);
                }
            }
        }
        for fact in body {
            let mut expressions = Vec::new();
            match fact {
                ResolvedFact::Eq(_, lhs, rhs) => {
                    collect(lhs, &mut expressions);
                    collect(rhs, &mut expressions);
                }
                ResolvedFact::Fact(expr) => collect(expr, &mut expressions),
            }
            for expr in expressions {
                let ResolvedExpr::Call(_, ResolvedCall::Func(function), args) = expr else {
                    unreachable!()
                };
                let read = &list.reads[consumed];
                assert_eq!(read.table, function.name);
                let proof = node.premises[consumed]
                    .map(|premise| self.lifted[premise.0])
                    .ok_or_else(|| fail("a matched row has no derivation"))?;
                consumed += 1;
                calls.insert(expr.to_string(), proof);
                outputs.insert(expr.to_string(), read.row.last().unwrap());
                if !function.role.is_global() {
                    for (index, arg) in args.iter().enumerate() {
                        let projected = self
                            .value_witness(
                                proofs,
                                node,
                                list,
                                &read.row[index],
                                &function.input[index],
                            )
                            .unwrap_or_else(|| proofs.push_projection(proof, index));
                        anchors.entry(arg.to_string()).or_insert(projected);
                        if let ResolvedExpr::Var(_, var) = arg {
                            anchors.entry(var.name.clone()).or_insert(projected);
                        }
                    }
                }
            }
            let (expr, output) = match fact {
                ResolvedFact::Eq(
                    _,
                    call @ ResolvedExpr::Call(_, ResolvedCall::Func(_), _),
                    ResolvedExpr::Var(_, output),
                ) => (call, output),
                ResolvedFact::Eq(
                    _,
                    ResolvedExpr::Var(_, output),
                    call @ ResolvedExpr::Call(_, ResolvedCall::Func(_), _),
                ) => (call, output),
                _ => continue,
            };
            let ResolvedExpr::Call(_, ResolvedCall::Func(function), args) = expr else {
                unreachable!()
            };
            let proof = calls[&expr.to_string()];
            let witness = if let Some(base) = self.value_witness(
                proofs,
                node,
                list,
                outputs[&expr.to_string()],
                function.output(),
            ) {
                base
            } else if function.subtype == FunctionSubtype::Constructor || function.role.is_global()
            {
                reflexive_at_lhs(proofs, proof)
            } else {
                proofs.push_projection(proof, args.len())
            };
            anchors.entry(output.name.clone()).or_insert(witness);
        }
        debug_assert_eq!(consumed, list.matches);
        for _ in 0..body.len() {
            for fact in body {
                if let ResolvedFact::Eq(_, ResolvedExpr::Var(_, left), ResolvedExpr::Var(_, right)) =
                    fact
                    && let Some(&proof) =
                        anchors.get(&left.name).or_else(|| anchors.get(&right.name))
                {
                    anchors.entry(left.name.clone()).or_insert(proof);
                    anchors.entry(right.name.clone()).or_insert(proof);
                }
            }
        }
        for fact in body {
            if let ResolvedFact::Eq(_, left, right) = fact {
                for (expression, other) in [(left, right), (right, left)] {
                    if !matches!(
                        expression,
                        ResolvedExpr::Call(_, ResolvedCall::Primitive(_), _)
                    ) {
                        continue;
                    }
                    let anchor = if let Some(&anchor) = anchors.get(&other.to_string()) {
                        Some(anchor)
                    } else if let ResolvedExpr::Call(_, ResolvedCall::Func(function), args) = other
                    {
                        let proof = calls[&other.to_string()];
                        Some(
                            if function.subtype == FunctionSubtype::Constructor
                                || function.role.is_global()
                            {
                                reflexive_at_lhs(proofs, proof)
                            } else {
                                proofs.push_projection(proof, args.len())
                            },
                        )
                    } else {
                        None
                    };
                    if let Some(anchor) = anchor {
                        anchors.insert(expression.to_string(), anchor);
                    }
                }
            }
        }
        // `body` ends with reads of the globals the head mentions, which
        // `flat` predates. Their facts prove nothing the head replay needs.
        let wanted = flat.recomputable.iter().filter(|skip| !**skip).count();
        let recomputable = recomputable_premises(body, &|_| false);
        let mut result = Vec::with_capacity(wanted);
        for (fact, skip) in body.iter().zip(recomputable) {
            if result.len() == wanted {
                break;
            }
            if skip {
                continue;
            }
            let binding = match fact {
                ResolvedFact::Eq(_, expression, ResolvedExpr::Var(_, variable))
                | ResolvedFact::Eq(_, ResolvedExpr::Var(_, variable), expression) => {
                    Some((expression, variable))
                }
                _ => None,
            };
            if let Some((expression, variable)) = binding
                && !anchors.contains_key(&variable.name)
                && !is_container_side_condition(fact)
            {
                let proof = self.body_expr(proofs, rule, body, expression, &calls, &anchors)?;
                let witness = reflexive_at_lhs(proofs, proof);
                anchors.insert(variable.name.clone(), witness);
            }
            let proof = if is_container_side_condition(fact) {
                proofs.side_condition()
            } else {
                match fact {
                    ResolvedFact::Eq(
                        _,
                        expr @ ResolvedExpr::Call(_, ResolvedCall::Func(function), _),
                        _,
                    ) if function.subtype == FunctionSubtype::Custom
                        && !function.role.is_global() =>
                    {
                        self.body_expr(proofs, rule, body, expr, &calls, &anchors)?
                    }
                    ResolvedFact::Eq(_, lhs, rhs) => {
                        let lhs = self.body_expr(proofs, rule, body, lhs, &calls, &anchors)?;
                        let rhs = self.body_expr(proofs, rule, body, rhs, &calls, &anchors)?;
                        let back = proofs.sym(lhs);
                        proofs.trans(back, rhs)
                    }
                    ResolvedFact::Fact(expr) => {
                        self.body_expr(proofs, rule, body, expr, &calls, &anchors)?
                    }
                }
            };
            result.push(proof);
        }
        Ok(result)
    }

    /// A proof ending at the term `expr` matched. `calls` holds the row each
    /// call of `body` matched, and `anchors` a proof ending at the term of
    /// each variable and argument.
    fn body_expr(
        &mut self,
        proofs: &mut ProofBuilder<'_>,
        rule: &'a ResolvedRule,
        body: &[ResolvedFact],
        expr: &ResolvedExpr,
        calls: &HashMap<String, ProofId>,
        anchors: &HashMap<String, ProofId>,
    ) -> Result<ProofId, Error> {
        if matches!(expr, ResolvedExpr::Call(_, ResolvedCall::Primitive(_), _))
            && let Some(&anchor) = anchors.get(&expr.to_string())
        {
            return Ok(anchor);
        }
        Ok(match expr {
            ResolvedExpr::Lit(_, value) => {
                let term = proofs.store.term_dag.lit(value.clone());
                proofs.fiat(term, term)
            }
            ResolvedExpr::Var(_, var) => *anchors
                .get(&var.name)
                .ok_or_else(|| fail(format!("no premise binds {}", var.name)))?,
            ResolvedExpr::Call(_, ResolvedCall::Func(function), args) => {
                let mut proof = calls[&expr.to_string()];
                if !function.role.is_global() {
                    for (index, arg) in args.iter().enumerate() {
                        if matches!(arg, ResolvedExpr::Call(_, ResolvedCall::Func(_), _)) {
                            let child = self.body_expr(proofs, rule, body, arg, calls, anchors)?;
                            proof = proofs.congr(proof, index, child);
                        }
                    }
                }
                proof
            }
            ResolvedExpr::Call(_, ResolvedCall::Primitive(primitive), _)
                if primitive.output().name() == "Unit" =>
            {
                let term = proofs.store.term_dag.lit(Literal::Unit);
                proofs.fiat(term, term)
            }
            ResolvedExpr::Call(_, ResolvedCall::Primitive(primitive), _)
                if !primitive.output().is_eq_sort()
                    && !primitive.output().is_eq_container_sort() =>
            {
                let index = body_expr_index(body, expr).unwrap();
                let term = self.body_value(proofs, rule, index, anchors)?;
                proofs.fiat(term, term)
            }
            ResolvedExpr::Call(_, ResolvedCall::Primitive(_), args) => {
                let arguments = args
                    .iter()
                    .map(|arg| self.body_expr(proofs, rule, body, arg, calls, anchors))
                    .collect::<Result<Vec<_>, _>>()?;
                let index = body_expr_index(body, expr).unwrap();
                self.element_read(proofs, rule, index, &arguments)
            }
            ResolvedExpr::Call(_, ResolvedCall::Values(_), _) => {
                return Err(fail("tuple source premise"));
            }
        })
    }

    /// The base value the expression at `index` of `rule`'s flat body
    /// computes, from the terms `anchors` end at.
    fn body_value(
        &mut self,
        proofs: &mut ProofBuilder<'_>,
        rule: &'a ResolvedRule,
        index: usize,
        anchors: &HashMap<String, ProofId>,
    ) -> Result<TermId, Error> {
        let mut bindings = self.globals.clone();
        for (name, &proof) in anchors {
            bindings.insert(name.clone(), proofs.store.get(proof).rhs());
        }
        let flat = self.flat_body(rule);
        for fact in &flat.facts {
            let binding = match fact {
                ResolvedFact::Eq(_, expression, ResolvedExpr::Var(_, variable))
                | ResolvedFact::Eq(_, ResolvedExpr::Var(_, variable), expression) => {
                    Some((expression, variable))
                }
                _ => None,
            };
            if let Some((expression, variable)) = binding
                && !bindings.contains_key(&variable.name)
                && let Ok(term) = eval_expr(
                    &rule.name,
                    expression,
                    &mut proofs.store.term_dag,
                    &bindings,
                )
            {
                bindings.insert(variable.name.clone(), term);
            }
        }
        let expression = body_exprs(&flat.facts)[index];
        eval_expr(
            &rule.name,
            expression,
            &mut proofs.store.term_dag,
            &bindings,
        )
        .map_err(|error| {
            fail(format!(
                "cannot reconstruct body value {expression} in {}: {error}",
                rule.name
            ))
        })
    }

    /// A rule body read an element out of a container with the primitive at
    /// `index` of `rule`'s flat body. Proves the element exists, from the
    /// proofs ending at the primitive's arguments.
    ///
    /// The call is named by where it sits rather than by the primitive's
    /// name, which would not pin down a validator since primitives are
    /// overloaded.
    fn element_read(
        &mut self,
        proofs: &mut ProofBuilder<'_>,
        rule: &'a ResolvedRule,
        index: usize,
        arguments: &[ProofId],
    ) -> ProofId {
        let terms: Vec<TermId> = arguments
            .iter()
            .map(|id| proofs.store.get(*id).rhs())
            .collect();
        let flat = self.flat_body(rule);
        let name = &rule.name;
        let ResolvedExpr::Call(_, ResolvedCall::Primitive(prim), _) =
            body_exprs(&flat.facts)[index]
        else {
            panic!("body node {index} of rule {name} is not a primitive call");
        };
        let validator = prim.validator().unwrap_or_else(|| {
            panic!(
                "primitive {} has no validator; proof support gates this",
                prim.name()
            )
        });
        let element = validator(&mut proofs.store.term_dag, &terms).unwrap_or_else(|| {
            panic!(
                "validator for {} rejected the argument terms of body node {index} in rule {name}",
                prim.name()
            )
        });
        if !prim.output().is_eq_sort() {
            return proofs.fiat(element, element);
        }
        // The resolved signature identifies the one argument whose sort can
        // hold the result. An unrelated argument term may contain the same
        // child, so term occurrence alone is not provenance.
        let container = prim
            .input()
            .iter()
            .position(|sort| holds_sort(sort, prim.output().name()))
            .expect("proof support should have found one container for a primitive projection");
        let path = proofs
            .store
            .projection_path_to_descendant(terms[container], element)
            .unwrap_or_else(|| {
                panic!(
                    "primitive projection: body node {index} of rule {name} read {} out of no \
                     descendant of container argument {container}",
                    proofs.store.term_dag.to_string(element)
                )
            });
        let mut projected = arguments[container];
        for child in path {
            projected = proofs.push_projection(projected, child);
        }
        projected
    }
}

/// The column of `plan`'s head holding the proof of the row `node` derives.
fn column(plan: &HeadPlan, node: &Derivation) -> Result<usize, Error> {
    plan.write(node.write)
        .map(|run| run.row(node.swapped))
        .ok_or_else(|| fail("recorded write is outside its source head"))
}

/// `t = t` for the term `proof` starts at.
fn reflexive_at_lhs(proofs: &mut ProofBuilder<'_>, proof: ProofId) -> ProofId {
    let back = proofs.sym(proof);
    proofs.trans(proof, back)
}

/// `t = t` for the term `proof` ends at; `proof` itself when it is already
/// reflexive.
///
/// Rebuilding rewrites a function row's proof into a congruence proof
/// `f(orig) = f(canon)`. The checker wants a reflexive premise for a
/// function fact and for a merge, at the canonical row.
pub(super) fn reflexive_at_rhs(proofs: &mut ProofBuilder<'_>, proof: ProofId) -> ProofId {
    let proposition = proofs.store.get(proof).proposition();
    if proposition.lhs == proposition.rhs {
        return proof;
    }
    proofs.reflexive(proof)
}

/// The two rows a merge collided on end at the view terms
/// `f(inputs.., output)`: the view head, the shared inputs, and the two
/// outputs.
fn merge_premise_view(
    proofs: &ProofBuilder<'_>,
    old: ProofId,
    new: ProofId,
) -> (String, Vec<TermId>, TermId, TermId) {
    let dag = &proofs.store.term_dag;
    let old_view = dag.get(proofs.store.get(old).rhs());
    let new_view = dag.get(proofs.store.get(new).rhs());
    match (old_view, new_view) {
        (Term::App(head, old_args), Term::App(_, new_args)) => {
            let old_output = *old_args.last().expect("merge view term has no args");
            let new_output = *new_args.last().expect("merge view term has no args");
            let inputs = old_args[..old_args.len() - 1].to_vec();
            (head.clone(), inputs, old_output, new_output)
        }
        _ => panic!(
            "merge premises should prove function application terms, got {old_view:?} and {new_view:?}"
        ),
    }
}

/// A firing's premise per fact of `flat`, `rule`'s flat body, and the
/// substitution they fix. Substitution entries come out in the order the
/// variables first occur in that body.
///
/// `matched` holds the premises of the facts that are not recomputable, in
/// body order. A recomputable fact's premise is rebuilt by evaluating the
/// fact against the bindings the earlier facts gave.
fn rule_premises(
    proofs: &mut ProofBuilder<'_>,
    rule: &ResolvedRule,
    flat: &FlatBody,
    matched: &[ProofId],
) -> Result<(Vec<ProofId>, IndexMap<String, TermId>), Error> {
    let mut matched = matched.iter();
    let mut substitution = IndexMap::default();
    let mut premises = Vec::with_capacity(flat.facts.len());
    for (fact, &recomputable) in flat.facts.iter().zip(&flat.recomputable) {
        let premise = if recomputable {
            proofs.recomputed_premise(&rule.name, fact, &substitution)
        } else {
            let premise = *matched.next().ok_or_else(|| {
                fail(format!(
                    "rule {} matched fewer rows than its body has facts",
                    rule.name
                ))
            })?;
            // Equality-fact premises `(= a b)` must stay non-reflexive.
            if is_custom_func_fact(fact) {
                reflexive_at_rhs(proofs, premise)
            } else {
                premise
            }
        };
        // Container side conditions carry only an `Eval` marker (no value);
        // their bindings are generated by `check_side_condition` at check
        // time, so there is nothing to unify here.
        if !is_container_side_condition(fact) {
            proofs.store.unify_fact(fact, premise, &mut substitution);
        }
        premises.push(premise);
    }
    Ok((premises, substitution))
}

/// Report where `program` states each of `conclusions`, a result of
/// [`ProofBuilder::conclusions`] for proofs in `store`.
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

impl ProofStore {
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
            // In proof normal form, this is the only way that function calls apppear.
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
                // if the call is a primitive we don't need to do anything
                // because proofs don't support primitves with children applications that are not primitives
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
            // The reflexive base the nested rewrite stands on. At lifting the
            // term is in hand, so the child's position is known here — which is
            // why the encoding needs to record none of this.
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
    /// [`crate::proofs::proof_head::trans`] makes: the child the step rewrites
    /// has to be the child it starts at. Panics otherwise.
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
    fn projection_path_to_descendant(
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
    use crate::util::IndexSet;
    use egglog_numeric_id::NumericId;

    #[test]
    fn rule_firing_keys_preserve_structural_sharing() {
        let mut proofs =
            ProofStore::new(TermDag::default(), HashMap::default(), HashSet::default());
        let mut synthesis = Synthesis::default();
        let mut store = ProofBuilder {
            store: &mut proofs,
            synthesis: &mut synthesis,
        };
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
