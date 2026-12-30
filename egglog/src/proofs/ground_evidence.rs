//! Import existing evidence and compose proofs for ground terms.

use super::ground::{Node, Row, fail};
use super::proof_builder::{ProofBuilder, reflexive_at_rhs};
use super::proof_checker::{ProofCheckError, eval_expr};
use super::proof_format::{Justification, ProofId, ProofStore, RecordedProofs};
use super::proof_origin::{ProofVisitor, visit_origins};
use crate::passes::Lowered;
use crate::passes::provenance::extraction::Evidence;
use crate::*;
use std::iter::once;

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

/// One ground request's proofs. Until [`Proofs::finish`] or
/// [`Proofs::record`] they are about the checking program as congruence
/// lowering took it.
pub(crate) struct Proofs<'program> {
    pub(crate) builder: ProofBuilder,
    /// The term the checking program binds each global to.
    pub(super) globals: HashMap<String, TermId>,
    program: &'program [ResolvedNCommand],
    lowered: Lowered<'program>,
}

impl<'program> Proofs<'program> {
    /// Prove the rows with evidence `rows`, returning their proofs in order.
    pub(super) fn lift(
        egraph: &'program EGraph,
        rows: &[Evidence],
    ) -> Result<(Self, Vec<ProofId>), Error> {
        let normalizers: HashMap<_, _> = egraph
            .type_info
            .sorts
            .values()
            .filter_map(|sort| sort.rebuild_container_normalizer())
            .collect();
        // The checker takes a base sort's value-constructor head as marking a
        // value, so the head must name exactly one primitive.
        let mut value_heads = HashSet::default();
        for sort in egraph.type_info.sorts.values() {
            if let Some(head) = sort.prim_value_constructor() {
                if egraph.type_info.get_prims(&head).map_or(0, <[_]>::len) != 1 {
                    return Err(fail(format!(
                        "ambiguous primitive value constructor {head}"
                    )));
                }
                value_heads.insert(head);
            }
        }
        let registry = egraph
            .provenance_registry
            .as_ref()
            .ok_or_else(|| fail("no recorded provenance"))?;
        let program = egraph.proof_check_program.as_slice();
        let mut store = ProofStore::new(TermDag::default(), normalizers, value_heads);
        let globals = global_bindings(program, &mut store.term_dag)
            .unwrap_or_else(|_| panic!("failed to gather globals from program"));
        let mut proofs = Self {
            builder: ProofBuilder::new(store),
            globals,
            program,
            lowered: Lowered::new(program),
        };
        let lifted = registry.lift(egraph, &proofs.lowered, rows, &mut proofs.builder)?;
        Ok((proofs, lifted))
    }

    /// Prove the looked-up rows. Returned nodes retain their input order.
    pub(super) fn import(
        egraph: &'program EGraph,
        nodes: Vec<Node>,
    ) -> Result<(Self, Vec<Node<ProofId>>), Error> {
        let values = nodes
            .iter()
            .filter_map(|node| node.row)
            .flat_map(|row| once(row.proof).chain(row.to_leader))
            .collect::<Vec<_>>();
        let (proofs, lifted) = Self::lift(egraph, &values)?;
        let imported: HashMap<_, _> = values.into_iter().zip(lifted).collect();
        let nodes = nodes
            .into_iter()
            .map(|node| Node {
                value: node.value,
                row: node.row.map(|row| Row {
                    kind: row.kind,
                    proof: imported[&row.proof],
                    to_leader: row.to_leader.map(|value| imported[&value]),
                }),
            })
            .collect();
        Ok((proofs, nodes))
    }

    pub(super) fn lhs(&self, proof: ProofId) -> TermId {
        self.builder.store.get(proof).lhs()
    }

    pub(super) fn rhs(&self, proof: ProofId) -> TermId {
        self.builder.store.get(proof).rhs()
    }

    /// `term = term`, for a term that needs no evidence.
    pub(super) fn fiat(&mut self, term: TermId) -> ProofId {
        self.builder.fiat(term, term)
    }

    /// Reverse an equality.
    pub(super) fn sym(&mut self, proof: ProofId) -> ProofId {
        self.builder.sym(proof)
    }

    /// Compose equalities. Panics unless their middle terms agree.
    pub(super) fn trans(&mut self, left: ProofId, right: ProofId) -> ProofId {
        self.builder.trans(left, right)
    }

    /// Establish reflexivity at a proof's right endpoint.
    fn reflexive(&mut self, proof: ProofId) -> ProofId {
        reflexive_at_rhs(&mut self.builder, proof)
    }

    /// Establish reflexivity at a child of the right endpoint. The child must exist.
    pub(super) fn project(&mut self, proof: ProofId, child: usize) -> ProofId {
        self.builder.push_projection(proof, child)
    }

    /// Rewrite a child of the right endpoint. Panics unless `step` starts at
    /// that child.
    pub(super) fn congr(&mut self, proof: ProofId, child: usize, step: ProofId) -> ProofId {
        self.builder.congr(proof, child, step)
    }

    /// The equalities `roots` depend on, themselves included. The marker of
    /// a container side condition states none.
    pub(super) fn dependencies(&self, roots: &[ProofId]) -> Vec<ProofId> {
        let mut pending = roots.iter().rev().copied().collect::<Vec<_>>();
        let mut seen = HashSet::default();
        let mut result = Vec::new();
        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            let justification = self.builder.store.get(id).justification();
            if !matches!(justification, Justification::Eval) {
                result.push(id);
            }
            pending.extend(justification.premises().into_iter().rev());
        }
        result
    }

    /// Find the requested equality in either orientation in `evidence`.
    pub(super) fn equality(
        &mut self,
        lhs: TermId,
        rhs: TermId,
        evidence: &[ProofId],
    ) -> Option<ProofId> {
        for &proof in evidence {
            let (from, to) = (self.lhs(proof), self.rhs(proof));
            if from == lhs && to == rhs {
                return Some(proof);
            }
            if to == lhs && from == rhs {
                return Some(self.sym(proof));
            }
        }
        None
    }

    /// Project `term` from either endpoint of the supplied evidence.
    fn witness(&mut self, term: TermId, evidence: &[ProofId]) -> Option<ProofId> {
        for &proof in evidence {
            for (endpoint, reverse) in [(self.rhs(proof), false), (self.lhs(proof), true)] {
                if let Some(path) = self.path(endpoint, term) {
                    let mut proof = if reverse { self.sym(proof) } else { proof };
                    for child in path {
                        proof = self.project(proof, child);
                    }
                    return Some(proof);
                }
            }
        }
        None
    }

    /// A projection path to `target`, including the empty path for `root` itself.
    fn path(&self, root: TermId, target: TermId) -> Option<Vec<usize>> {
        if root == target {
            return Some(vec![]);
        }
        let mut pending = vec![(root, vec![])];
        let mut seen = HashSet::default();
        while let Some((term, path)) = pending.pop() {
            if !seen.insert(term) {
                continue;
            }
            if let Term::App(_, children) = self.builder.store.term_dag.get(term) {
                for (index, &child) in children.iter().enumerate().rev() {
                    let mut path = path.clone();
                    path.push(index);
                    if child == target {
                        return Some(path);
                    }
                    pending.push((child, path));
                }
            }
        }
        None
    }

    /// Whether reflexivity is justified by a literal or a base value constructor.
    fn value_term(&self, term: TermId) -> bool {
        match self.builder.store.term_dag.get(term) {
            Term::Lit(_) => true,
            Term::App(head, children) => {
                self.builder.store.prim_value_constructors.contains(head)
                    && children.iter().all(|&child| self.value_term(child))
            }
            Term::Var(_) => false,
        }
    }

    /// Replace proved argument terms by their leaders and normalize containers.
    fn leader(&mut self, term: TermId, arguments: &[ProofId]) -> TermId {
        if let Some(&proof) = arguments.iter().find(|&&proof| self.lhs(proof) == term) {
            return self.rhs(proof);
        }
        if let Term::App(head, children) = self.builder.store.term_dag.get(term).clone()
            && self.builder.store.container_normalizers.contains_key(&head)
        {
            let children = children
                .into_iter()
                .map(|child| self.leader(child, arguments))
                .collect();
            let term = self.builder.store.term_dag.app(head, children);
            return self.builder.store.normalize_container(term);
        }
        term
    }

    /// Prove `lhs = rhs` using argument-to-leader equalities and reachable evidence.
    /// Errors when the requested endpoints cannot be connected. A container whose
    /// shape changed during normalization needs a witness of its original shape.
    pub(super) fn certificate(
        &mut self,
        lhs: TermId,
        rhs: TermId,
        arguments: &[ProofId],
        evidence: &[ProofId],
    ) -> Result<ProofId, Error> {
        if let Some(proof) = self.equality(lhs, rhs, evidence) {
            return Ok(proof);
        }
        if lhs == rhs && self.value_term(lhs) {
            return Ok(self.fiat(lhs));
        }
        if let Some(anchor) = self.witness(lhs, evidence) {
            if lhs == rhs {
                return Ok(self.reflexive(anchor));
            }
            let mismatch = || fail("primitive evaluation does not preserve the requested equality");
            if self.leader(lhs, arguments) != rhs {
                return Err(mismatch());
            }
            // As in runtime container rebuilding, rewrite equality-sort leaves
            // at every occurrence, then normalize the resulting container.
            let mut proof = self.reflexive(anchor);
            for &argument in arguments {
                proof = self.builder.store.expand_congr_all(proof, argument);
            }
            let proof = self.builder.normalize(proof);
            if self.rhs(proof) != rhs {
                return Err(mismatch());
            }
            return Ok(proof);
        }
        let anchor = self.witness(rhs, evidence).ok_or_else(|| {
            fail(format!(
                "Could not find term {} in the e-graph",
                self.builder.store.term_dag.to_string(lhs)
            ))
        })?;
        let Term::App(_, selected) = self.builder.store.term_dag.get(lhs).clone() else {
            return Err(fail(
                "a non-container primitive result needs an existing equality",
            ));
        };
        let mut targets = selected
            .into_iter()
            .map(|term| Some((term, self.leader(term, arguments))))
            .collect::<Vec<_>>();
        let Term::App(_, actual) = self.builder.store.term_dag.get(self.rhs(anchor)).clone() else {
            return Err(fail("a container witness must end at an application"));
        };
        let mut proof = self.reflexive(anchor);
        for (index, actual) in actual.into_iter().enumerate() {
            let target = targets
                .iter_mut()
                .find(|target| target.is_some_and(|(_, leader)| leader == actual))
                .ok_or_else(|| fail("container witness has incompatible elements"))?;
            let (term, leader) = target.take().unwrap();
            let projected = self.project(anchor, index);
            let mut child_evidence = vec![projected];
            child_evidence.extend_from_slice(evidence);
            let step = self.certificate(term, leader, arguments, &child_evidence)?;
            let step = self.sym(step);
            proof = self.congr(proof, index, step);
        }
        let proof = self.builder.store.normalize_step(proof);
        let proof = self.sym(proof);
        if targets.iter().any(Option::is_some) || self.lhs(proof) != lhs || self.rhs(proof) != rhs {
            return Err(fail(format!(
                "Could not find term {} in the e-graph",
                self.builder.store.term_dag.to_string(lhs)
            )));
        }
        Ok(proof)
    }

    /// Return the proofs, lifted to the checking program as written, visiting
    /// the source positions of the head conclusions `roots` depend on.
    pub(crate) fn finish(
        mut self,
        roots: &[ProofId],
        visit: Option<&mut ProofVisitor<'_>>,
    ) -> ProofStore {
        self.lowered.lift(&mut self.builder);
        if let Some(visit) = visit {
            let conclusions = self.builder.conclusions(roots);
            let store = &self.builder.store;
            visit_origins(self.program, &self.lowered, store, &conclusions, visit);
        }
        self.builder.store
    }

    /// Capture the proofs `roots`, lifted to the checking program as written,
    /// for later use.
    pub(super) fn record(mut self, roots: Vec<ProofId>) -> RecordedProofs {
        self.lowered.lift(&mut self.builder);
        let conclusions = self.builder.conclusions(&roots);
        RecordedProofs {
            program_len: self.program.len(),
            store: self.builder.store,
            roots,
            conclusions,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proofs::proof_origin::ProofOrigin;

    fn graph() -> EGraph {
        let mut graph = EGraph::new_with_proofs();
        graph
            .parse_and_run_program(
                None,
                r#"
            (datatype E (A) (B) (F E) (G E))
            (let input (A))
            (let spare (B))
            (rule ((= x (A))) ((F x)) :name "make-f")
            (rule ((= x (F (A)))) ((G x)) :name "make-g")
            (run 2)
        "#,
            )
            .unwrap();
        graph
    }

    /// The terms `G(F(A))`, `F(A)`, and the global `spare`, with their sort.
    fn requests(graph: &EGraph) -> (TermDag, Vec<(TermId, ArcSort)>) {
        let mut terms = TermDag::default();
        let a = terms.app("A".into(), vec![]);
        let f = terms.app("F".into(), vec![a]);
        let g = terms.app("G".into(), vec![f]);
        let spare = terms.app("spare".into(), vec![]);
        let sort = graph.get_sort_by_name("E").unwrap().clone();
        let roots = [g, f, spare].map(|root| (root, sort.clone())).to_vec();
        (terms, roots)
    }

    type OriginEvent = (String, usize, Vec<usize>, String, String, usize);

    fn origin_event(store: &ProofStore, id: ProofId, origin: ProofOrigin<'_>) -> OriginEvent {
        let (kind, action, path, program_len) = match origin {
            ProofOrigin::GlobalTerm {
                action,
                path,
                program,
            } => ("global-term".into(), action, path.to_vec(), program.len()),
            ProofOrigin::GlobalUnion {
                action,
                swapped,
                program,
            } => (
                format!("global-union-{swapped}"),
                action,
                vec![],
                program.len(),
            ),
            ProofOrigin::Rule {
                rule,
                action,
                path,
                program,
            } => (
                format!("rule:{}", rule.name),
                action,
                path.to_vec(),
                program.len(),
            ),
        };
        let proof = store.get(id);
        (
            kind,
            action,
            path,
            store.term_dag().to_string(proof.lhs()),
            store.term_dag().to_string(proof.rhs()),
            program_len,
        )
    }

    #[test]
    fn a_recorded_capture_replays_the_proofs_and_origins_of_a_direct_request() {
        let graph = graph();
        let (terms, requested) = requests(&graph);
        let (proofs, direct_roots) = graph.compose_existing_terms(&terms, &requested).unwrap();
        let mut direct_events = Vec::new();
        let mut direct = proofs.finish(
            &direct_roots,
            Some(&mut |store, id, origin| direct_events.push(origin_event(store, id, origin))),
        );
        let recorded = graph.record_existing_terms(&terms, &requested).unwrap();
        let mut events = Vec::new();
        let (mut replayed, replayed_roots) = recorded
            .lift_with_visitor(&graph, &mut |store, id, origin| {
                events.push(origin_event(store, id, origin))
            });
        assert!(!events.is_empty());
        assert_eq!(direct_events, events);
        assert_eq!(direct_roots.len(), replayed_roots.len());
        for (&direct_root, &replayed_root) in direct_roots.iter().zip(&replayed_roots) {
            assert_eq!(
                direct.proof_to_string(direct_root),
                replayed.proof_to_string(replayed_root)
            );
        }
        let program = recorded.checking_program(&graph);
        direct.check_proofs(&direct_roots, program).unwrap();
        replayed.check_proofs(&replayed_roots, program).unwrap();
    }

    #[test]
    fn visiting_omits_the_origins_of_proofs_the_roots_do_not_use() {
        let graph = graph();
        let (terms, requested) = requests(&graph);
        let visit = |requested: &[(TermId, ArcSort)], wanted: usize| {
            let (proofs, roots) = graph.compose_existing_terms(&terms, requested).unwrap();
            let mut events = Vec::new();
            let mut store = proofs.finish(
                &roots[..wanted],
                Some(&mut |store, id, origin| events.push(origin_event(store, id, origin))),
            );
            store
                .check_proofs(&roots[..wanted], graph.proof_checking_program())
                .unwrap();
            events
        };
        // Importing the evidence of all three terms visits no more than
        // importing the evidence of the one whose proof is wanted.
        let alone = visit(&requested[..1], 1);
        let among_others = visit(&requested, 1);
        assert!(!alone.is_empty());
        assert_eq!(alone, among_others);
        assert!(among_others.iter().all(|event| event.3 != "(B)"));
        let all = visit(&requested, 3);
        assert!(all.iter().any(|event| event.3 == "(B)"));
    }
}
