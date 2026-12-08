//! Interpret lowered-program derivations as source equalities.

use super::ground::fail;
use super::proof_checker::{gather_global_actions, is_container_side_condition};
use super::proof_encoding_helpers::{body_expr_index, recomputable_premises};
use super::proof_extractor::RootExtractor;
use super::proof_format::{HeadConclusion, HeadEvidence, RawProof, RawProofId, RawProofStore};
use super::proof_head::{HeadPlan, HeadPosition, HeadProof, HeadRun};
use super::provenance::{ActionList, State, instrument};
use super::provenance_extraction::{Derivation, DerivationId, Derivations, Evidence};
use crate::ast::{
    Command, Expr, FunctionSubtype, Literal, Parser, ResolvedAction, ResolvedExpr, ResolvedFact,
    ResolvedFunctionDecl, ResolvedNCommand, ResolvedRule,
};
use crate::congruence::{Origin, Program};
use crate::core::ResolvedCall;
use crate::util::HashMap;
use crate::{ArcSort, EGraph, Error};
use std::slice::from_ref;

/// The recorded action lists of a lowered program, and what each means for
/// the program before lowering.
#[derive(Clone, Default)]
pub(crate) struct Registry {
    /// The recorded action lists by number.
    pub lists: Vec<ActionList>,
    /// What a firing of each of `lists` means, or `None` if it proves no
    /// equality.
    pub origins: Vec<Option<Origin>>,
    /// The action list and position of each write, by the write's number.
    pub writes: Vec<(usize, usize)>,
    pub missing: String,
}

impl Registry {
    /// Instrument the next commands of the program this registry describes.
    pub(crate) fn instrument(
        &mut self,
        program: Program,
        parser: &mut Parser,
        state: &mut State,
    ) -> Vec<Command> {
        debug_assert_eq!(
            (self.lists.len(), self.writes.len()),
            (state.next_list, state.next_write)
        );
        let (commands, origins): (Vec<_>, Vec<_>) = program
            .commands
            .into_iter()
            .map(|item| (item.command, item.origin))
            .unzip();
        let recorded = instrument(commands, parser, state);
        for (command, list) in recorded.lists {
            self.lists.push(list);
            self.origins.push(origins[command].clone());
        }
        self.writes.extend(recorded.writes);
        self.missing.clone_from(&state.missing);
        recorded.commands
    }

    /// Prove the rows with evidence `roots` from the program `graph` checks
    /// proofs against.
    pub(super) fn extract(
        &self,
        graph: &EGraph,
        roots: &[Evidence],
    ) -> Result<(RawProofStore, Vec<RawProofId>), Error> {
        let (derivations, roots) =
            Derivations::extract(graph, &self.lists, &self.writes, &self.missing, roots)?;
        lift(
            graph,
            graph.proof_checking_program(),
            &self.lists,
            &self.origins,
            &derivations,
            &roots,
        )
    }
}

/// Interpret derivations of a lowered program as proofs about `source`, the
/// program before flattening, global lowering, and congruence lowering.
///
/// `lists` are the lowered program's recorded action lists, `origins` says
/// what a firing of each means, and `graph` ran the lowered program.
pub(super) fn lift(
    graph: &EGraph,
    source: &[ResolvedNCommand],
    lists: &[ActionList],
    origins: &[Option<Origin>],
    derivations: &Derivations,
    roots: &[DerivationId],
) -> Result<(RawProofStore, Vec<RawProofId>), Error> {
    let mut lifting = Lifter {
        graph,
        lists,
        origins,
        derivations,
        raw: RawProofStore::default(),
        lifted: Vec::new(),
        actions: gather_global_actions(source).collect(),
        rules: source
            .iter()
            .filter_map(|command| {
                if let ResolvedNCommand::NormRule { rule } = command {
                    Some((rule.name.as_str(), rule))
                } else {
                    None
                }
            })
            .collect(),
        functions: source
            .iter()
            .filter_map(|command| {
                if let ResolvedNCommand::Function(function) = command {
                    Some((function.name.as_str(), function))
                } else {
                    None
                }
            })
            .collect(),
        positions: HashMap::default(),
    };
    for node in &derivations.nodes {
        let proof = lifting.node(node)?;
        lifting.lifted.push(proof);
    }
    let roots = roots.iter().map(|id| lifting.lifted[id.0]).collect();
    Ok((lifting.raw, roots))
}

struct Lifter<'a> {
    graph: &'a EGraph,
    lists: &'a [ActionList],
    origins: &'a [Option<Origin>],
    derivations: &'a Derivations,
    raw: RawProofStore,
    lifted: Vec<RawProofId>,
    actions: Vec<&'a ResolvedAction>,
    rules: HashMap<&'a str, &'a ResolvedRule>,
    functions: HashMap<&'a str, &'a ResolvedFunctionDecl>,
    /// The writing positions of the source head each action list lowers, by
    /// the list's number.
    positions: HashMap<usize, Vec<(HeadRun, HeadPosition)>>,
}

impl<'a> Lifter<'a> {
    fn add(&mut self, proof: RawProof) -> RawProofId {
        self.raw.add_proof(proof)
    }

    fn sym(&mut self, proof: RawProofId) -> RawProofId {
        self.add(RawProof::Sym(proof))
    }

    fn reflexive(&mut self, proof: RawProofId, lhs: bool) -> RawProofId {
        let back = self.sym(proof);
        self.add(if lhs {
            RawProof::Trans(proof, back)
        } else {
            RawProof::Trans(back, proof)
        })
    }

    /// The table holding the row `node` derives.
    fn table(&self, node: &Derivation) -> &'a str {
        &self.lists[node.list].writes[node.write].table
    }

    fn node(&mut self, node: &Derivation) -> Result<RawProofId, Error> {
        let list = &self.lists[node.list];
        let derivations = self.derivations;
        let dependencies: Vec<_> = node
            .premises
            .iter()
            .flatten()
            .map(|id| (&derivations.nodes[id.0], self.lifted[id.0]))
            .collect();
        let origins = self.origins;
        let origin = origins[node.list]
            .as_ref()
            .ok_or_else(|| fail("a recorded write proves no equality"))?;
        match origin {
            Origin::Compress => Ok(self.add(RawProof::Trans(dependencies[0].1, dependencies[1].1))),
            Origin::Rebuild { function, columns } => {
                let (_, mut proof) = dependencies
                    .iter()
                    .copied()
                    .find(|(row, _)| self.table(row) == function)
                    .ok_or_else(|| fail("rebuilding has no previous view row"))?;
                let view = &self.graph.functions[function];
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
                        let mut step = self.add(RawProof::Proj(proof, column));
                        for &(row, leaf) in &dependencies {
                            if self
                                .graph
                                .proof_state
                                .uf_parent
                                .values()
                                .any(|table| table == self.table(row))
                            {
                                step = self.add(RawProof::CongrAll(step, leaf));
                            }
                        }
                        self.add(RawProof::ContainerNormalize(step))
                    } else if canonicalized {
                        // The actions looked each column up; an unchanged one
                        // has no premise.
                        match node.premises[list.matches + position] {
                            Some(parent) => self.lifted[parent.0],
                            None => continue,
                        }
                    } else {
                        // The query matched the column's parent row.
                        dependencies
                            .get(1)
                            .map(|(_, proof)| *proof)
                            .ok_or_else(|| fail("rebuilding has no equality for its column"))?
                    };
                    proof = if column == output && view.decl.role.is_constructor_view() {
                        let back = self.sym(step);
                        self.add(RawProof::Trans(back, proof))
                    } else {
                        self.add(RawProof::Congr(proof, column, step))
                    };
                }
                Ok(proof)
            }
            Origin::ParentCollision => self.collision(node, &dependencies, true),
            Origin::ViewCollision => self.collision(node, &dependencies, false),
            Origin::Merge(function) => {
                let evidence = self.evidence(node, list, 2)?;
                let column = if self.table(node) == function {
                    None
                } else {
                    // The merge expression wrote the row.
                    let merge = self
                        .functions
                        .get(function.as_str())
                        .and_then(|function| function.merge.as_ref())
                        .ok_or_else(|| fail(format!("no source merge for {function}")))?;
                    let expr = &merge.result;
                    let actions = [ResolvedAction::Expr(expr.span(), expr.clone())];
                    Some(self.column(&actions, node)?)
                };
                Ok(self.add(RawProof::MergeHead(
                    function.clone(),
                    dependencies[0].1,
                    dependencies[1].1,
                    evidence,
                    column,
                )))
            }
            Origin::Rule { name, body } => {
                let premises = self.premises(name, body, node, list)?;
                let bridges = self.evidence(node, list, list.matches)?;
                let rule = self
                    .rules
                    .get(name.as_str())
                    .copied()
                    .ok_or_else(|| fail(format!("no source rule {name}")))?;
                let column = self.column(&rule.head.0, node)?;
                Ok(self.add(RawProof::Rule(
                    name.clone(),
                    premises,
                    bridges,
                    column as i64,
                )))
            }
            Origin::Action(action) => {
                let source = self
                    .actions
                    .get(*action)
                    .copied()
                    .ok_or_else(|| fail(format!("no source action {action}")))?;
                let conclusion = if self.graph.functions[self.table(node)].decl.role.is_global() {
                    HeadConclusion::Binding
                } else {
                    HeadConclusion::Column(self.column(from_ref(source), node)?)
                };
                let bridges = self.evidence(node, list, 0)?;
                Ok(self.add(RawProof::Action(*action, bridges, conclusion)))
            }
        }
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

    fn collision(
        &mut self,
        node: &Derivation,
        premises: &[(&Derivation, RawProofId)],
        parent: bool,
    ) -> Result<RawProofId, Error> {
        if node.write > 0 {
            return Err(fail("a collision keeps one of its rows"));
        }
        let (old, new) = (premises[0].1, premises[1].1);
        let (hi, lo) = if node.swapped { (new, old) } else { (old, new) };
        Ok(if parent {
            let back = self.sym(hi);
            self.add(RawProof::Trans(back, lo))
        } else {
            let back = self.sym(lo);
            self.add(RawProof::Trans(hi, back))
        })
    }

    /// The column of the source head `actions` holding the proof of the row
    /// `node` derives.
    fn column(&mut self, actions: &[ResolvedAction], node: &Derivation) -> Result<usize, Error> {
        let positions = self.positions.entry(node.list).or_insert_with(|| {
            let mut next = 0;
            let plan = HeadPlan::new(actions, &mut || {
                next += 1;
                format!("@lift{next}")
            });
            plan.sites()
                .into_iter()
                .filter(|(_, position)| !matches!(position, HeadPosition::Call))
                .collect()
        });
        let (run, position) = positions
            .get(node.write)
            .copied()
            .ok_or_else(|| fail("recorded write is outside its source head"))?;
        let proof = match position {
            HeadPosition::Built => HeadProof::Canonical,
            HeadPosition::Guest => HeadProof::GuestView,
            HeadPosition::Set => HeadProof::Canonical,
            HeadPosition::Union if node.swapped => HeadProof::EdgeFromRhs,
            HeadPosition::Union => HeadProof::EdgeFromLhs,
            HeadPosition::Call => unreachable!(),
        };
        Ok(run.column(proof))
    }

    /// The plain value a firing matched in `column`, as a term that needs no
    /// proof. `None` for sorts whose values are equality classes.
    fn value_witness(
        &mut self,
        node: &Derivation,
        list: &ActionList,
        column: &Expr,
        sort: &ArcSort,
    ) -> Option<RawProofId> {
        if sort.is_eq_sort() || sort.is_eq_container_sort() {
            return None;
        }
        let term = match column {
            Expr::Lit(_, literal) => self.raw.term_dag.lit(literal.clone()),
            Expr::Var(_, name) => {
                let position = list
                    .vars
                    .iter()
                    .position(|var| var == name)
                    .expect("a firing records the plain values its query binds");
                RootExtractor::new()
                    .extract(
                        self.graph,
                        &mut self.raw.term_dag,
                        node.vars[position],
                        sort,
                    )
                    .expect("base values and base containers reconstruct without equality lookup")
            }
            Expr::Call(..) => unreachable!("lowered query atoms are flat"),
        };
        Some(self.add(RawProof::Fiat(term, term)))
    }

    /// The proof of each fact of `body`, the lowered query of the rule
    /// `name`, that lifting does not recompute.
    fn premises(
        &mut self,
        name: &str,
        body: &[ResolvedFact],
        node: &Derivation,
        list: &ActionList,
    ) -> Result<Vec<RawProofId>, Error> {
        let mut calls = HashMap::default();
        let mut anchors: HashMap<String, RawProofId> = HashMap::default();
        let mut consumed = 0;
        let mut outputs = HashMap::default();
        fn collect<'a>(expr: &'a ResolvedExpr, calls: &mut Vec<&'a ResolvedExpr>) {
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
                            .value_witness(node, list, &read.row[index], &function.input[index])
                            .unwrap_or_else(|| self.add(RawProof::Proj(proof, index)));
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
            let witness = if let Some(base) =
                self.value_witness(node, list, outputs[&expr.to_string()], function.output())
            {
                base
            } else if function.subtype == FunctionSubtype::Constructor || function.role.is_global()
            {
                self.reflexive(proof, true)
            } else {
                self.add(RawProof::Proj(proof, args.len()))
            };
            anchors.entry(output.name.clone()).or_insert(witness);
        }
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
                                self.reflexive(proof, true)
                            } else {
                                self.add(RawProof::Proj(proof, args.len()))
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
        let recomputable = recomputable_premises(body, &|_| false);
        let mut result = Vec::new();
        for (fact, skip) in body.iter().zip(recomputable) {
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
                let proof = self.body_expr(name, body, expression, &calls, &anchors)?;
                let witness = self.reflexive(proof, true);
                anchors.insert(variable.name.clone(), witness);
            }
            let proof = if is_container_side_condition(fact) {
                self.add(RawProof::Eval)
            } else {
                match fact {
                    ResolvedFact::Eq(
                        _,
                        expr @ ResolvedExpr::Call(_, ResolvedCall::Func(function), _),
                        _,
                    ) if function.subtype == FunctionSubtype::Custom
                        && !function.role.is_global() =>
                    {
                        self.body_expr(name, body, expr, &calls, &anchors)?
                    }
                    ResolvedFact::Eq(_, lhs, rhs) => {
                        let lhs = self.body_expr(name, body, lhs, &calls, &anchors)?;
                        let rhs = self.body_expr(name, body, rhs, &calls, &anchors)?;
                        let back = self.sym(lhs);
                        self.add(RawProof::Trans(back, rhs))
                    }
                    ResolvedFact::Fact(expr) => {
                        self.body_expr(name, body, expr, &calls, &anchors)?
                    }
                }
            };
            result.push(proof);
        }
        debug_assert_eq!(consumed, list.matches);
        Ok(result)
    }

    fn body_expr(
        &mut self,
        name: &str,
        body: &[ResolvedFact],
        expr: &ResolvedExpr,
        calls: &HashMap<String, RawProofId>,
        anchors: &HashMap<String, RawProofId>,
    ) -> Result<RawProofId, Error> {
        if matches!(expr, ResolvedExpr::Call(_, ResolvedCall::Primitive(_), _))
            && let Some(&anchor) = anchors.get(&expr.to_string())
        {
            return Ok(anchor);
        }
        Ok(match expr {
            ResolvedExpr::Lit(_, value) => {
                let term = self.raw.term_dag.lit(value.clone());
                self.add(RawProof::Fiat(term, term))
            }
            ResolvedExpr::Var(_, var) => *anchors
                .get(&var.name)
                .ok_or_else(|| fail(format!("no premise binds {}", var.name)))?,
            ResolvedExpr::Call(_, ResolvedCall::Func(function), args) => {
                let mut proof = calls[&expr.to_string()];
                if !function.role.is_global() {
                    for (index, arg) in args.iter().enumerate() {
                        if matches!(arg, ResolvedExpr::Call(_, ResolvedCall::Func(_), _)) {
                            let child = self.body_expr(name, body, arg, calls, anchors)?;
                            proof = self.add(RawProof::Congr(proof, index, child));
                        }
                    }
                }
                proof
            }
            ResolvedExpr::Call(_, ResolvedCall::Primitive(primitive), _)
                if primitive.output().name() == "Unit" =>
            {
                let term = self.raw.term_dag.lit(Literal::Unit);
                self.add(RawProof::Fiat(term, term))
            }
            ResolvedExpr::Call(_, ResolvedCall::Primitive(primitive), _)
                if !primitive.output().is_eq_sort()
                    && !primitive.output().is_eq_container_sort() =>
            {
                let mut bindings: Vec<_> = anchors
                    .iter()
                    .map(|(name, proof)| (name.clone(), *proof))
                    .collect();
                bindings.sort_by(|left, right| left.0.cmp(&right.0));
                self.add(RawProof::BodyValue(
                    name.to_owned(),
                    body_expr_index(body, expr).unwrap(),
                    bindings,
                ))
            }
            ResolvedExpr::Call(_, ResolvedCall::Primitive(_), args) => {
                let arguments = args
                    .iter()
                    .map(|arg| self.body_expr(name, body, arg, calls, anchors))
                    .collect::<Result<_, _>>()?;
                self.add(RawProof::ProjPrim(
                    name.to_owned(),
                    body_expr_index(body, expr).unwrap(),
                    arguments,
                ))
            }
            ResolvedExpr::Call(_, ResolvedCall::Values(_), _) => {
                return Err(fail("tuple source premise"));
            }
        })
    }
}
