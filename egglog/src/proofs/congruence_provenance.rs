//! Interpret lowered-program derivations as source equalities.

use super::ground::fail;
use super::proof_checker::{gather_global_actions, is_container_side_condition};
use super::proof_encoding_helpers::{body_expr_index, recomputable_premises};
use super::proof_extractor::RootExtractor;
use super::proof_format::{HeadConclusion, HeadEvidence, RawProof, RawProofId, RawProofStore};
use super::proof_head::{HeadPlan, HeadPosition, HeadProof, HeadRun};
use super::provenance::{Block, Record, State, instrument};
use super::provenance_extraction::{Derivation, DerivationId, Derivations};
use crate::ast::{
    Action, Command, Expr, Fact, FunctionSubtype, Literal, Parser, ResolvedAction, ResolvedExpr,
    ResolvedFact, ResolvedFunctionDecl, ResolvedNCommand, ResolvedRule,
};
use crate::congruence::{Origin, Program};
use crate::core::ResolvedCall;
use crate::sort::S;
use crate::util::HashMap;
use crate::{ArcSort, EGraph, Error, Value};
use std::slice::from_ref;

#[derive(Clone, Default)]
pub(crate) struct Registry {
    pub blocks: HashMap<String, Block>,
    pub records: HashMap<String, Record>,
    pub sites: HashMap<(String, usize), String>,
    pub origins: Vec<Origin>,
    pub missing: String,
    pub read_dependency: String,
}

impl Registry {
    pub(crate) fn instrument(
        &mut self,
        program: Program,
        parser: &mut Parser,
        state: &mut State,
    ) -> Vec<Command> {
        let offset = self.origins.len();
        let (commands, origins): (Vec<_>, Vec<_>) = program
            .commands
            .into_iter()
            .map(|item| (item.command, item.origin))
            .unzip();
        self.origins.extend(origins);
        let recorded = instrument(commands, parser, state);
        self.blocks
            .extend(recorded.blocks.into_iter().map(|(name, mut block)| {
                block.command += offset;
                (name, block)
            }));
        self.records.extend(recorded.records);
        self.sites.extend(recorded.sites);
        self.missing.clone_from(&state.missing);
        self.read_dependency.clone_from(&state.read_dependency);
        recorded.commands
    }

    pub(super) fn extract(
        &self,
        graph: &EGraph,
        roots: &[Value],
    ) -> Result<(RawProofStore, Vec<RawProofId>), Error> {
        let (derivations, roots) = Derivations::extract(
            graph,
            &self.blocks,
            &self.records,
            &self.sites,
            &self.missing,
            &self.read_dependency,
            roots,
        )?;
        lift(graph, &self.blocks, &self.origins, &derivations, &roots)
    }
}

pub(super) fn lift(
    graph: &EGraph,
    blocks: &HashMap<String, Block>,
    origins: &[Origin],
    derivations: &Derivations,
    roots: &[DerivationId],
) -> Result<(RawProofStore, Vec<RawProofId>), Error> {
    let mut lifting = Lifter {
        graph,
        blocks,
        origins,
        derivations,
        raw: RawProofStore::new(&graph.proof_state.proof_names),
        lifted: Vec::new(),
        actions: gather_global_actions(graph.proof_checking_program()).collect(),
        rules: graph
            .proof_checking_program()
            .iter()
            .filter_map(|command| {
                if let ResolvedNCommand::NormRule { rule } = command {
                    Some((rule.name.as_str(), rule))
                } else {
                    None
                }
            })
            .collect(),
        functions: graph
            .proof_checking_program()
            .iter()
            .filter_map(|command| {
                if let ResolvedNCommand::Function(function) = command {
                    Some((function.name.as_str(), function))
                } else {
                    None
                }
            })
            .collect(),
        sites: HashMap::default(),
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
    blocks: &'a HashMap<String, Block>,
    origins: &'a [Origin],
    derivations: &'a Derivations,
    raw: RawProofStore,
    lifted: Vec<RawProofId>,
    actions: Vec<&'a ResolvedAction>,
    rules: HashMap<&'a str, &'a ResolvedRule>,
    functions: HashMap<&'a str, &'a ResolvedFunctionDecl>,
    sites: HashMap<usize, Vec<(HeadRun, HeadPosition)>>,
}

impl Lifter<'_> {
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

    fn node(&mut self, node: &Derivation) -> Result<RawProofId, Error> {
        let block = &self.blocks[&node.block];
        let dependencies: Vec<_> = node
            .premises
            .iter()
            .flatten()
            .map(|id| (&self.derivations.nodes[id.0], self.lifted[id.0]))
            .collect();
        match &self.origins[block.command] {
            Origin::Compress => Ok(self.add(RawProof::Trans(dependencies[0].1, dependencies[1].1))),
            Origin::Rebuild { function, columns } => {
                let (old, mut proof) = dependencies
                    .iter()
                    .copied()
                    .find(|(row, _)| &row.table == function)
                    .ok_or_else(|| fail("rebuilding has no previous view row"))?;
                let role = self.graph.functions[function].decl.role;
                for &column in columns {
                    if old.row[column] == node.row[column] {
                        continue;
                    }
                    let ty = self.graph.functions[function]
                        .func_type
                        .input
                        .iter()
                        .chain(&self.graph.functions[function].func_type.outputs)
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
                                .any(|table| table == &row.table)
                            {
                                step = self.add(RawProof::CongrAll(step, leaf));
                            }
                        }
                        self.add(RawProof::ContainerNormalize(step))
                    } else {
                        dependencies
                            .iter()
                            .find(|(row, _)| {
                                row.row.len() == 2
                                    && row.row[0] == old.row[column]
                                    && row.row[1] == node.row[column]
                            })
                            .map(|(_, proof)| *proof)
                            .ok_or_else(|| {
                                fail("rebuilding has no recorded equality for a changed column")
                            })?
                    };
                    proof = if column + 1 == old.row.len() && role.is_constructor_view() {
                        let back = self.sym(step);
                        self.add(RawProof::Trans(back, proof))
                    } else {
                        self.add(RawProof::Congr(proof, column, step))
                    };
                }
                Ok(proof)
            }
            Origin::Source(source, action) => match source.as_ref() {
                ResolvedNCommand::Sort { .. } => self.collision(node, &dependencies, true),
                ResolvedNCommand::Function(function)
                    if function.subtype == FunctionSubtype::Constructor
                        || function.role.is_global() =>
                {
                    self.collision(node, &dependencies, false)
                }
                ResolvedNCommand::Function(function) => {
                    let evidence = self.evidence(&dependencies, 2);
                    let column = if node.table == function.name {
                        None
                    } else {
                        let original = self
                            .functions
                            .get(function.name.as_str())
                            .copied()
                            .unwrap_or(function);
                        let expr = &original.merge.as_ref().unwrap().result;
                        let actions = [ResolvedAction::Expr(expr.span(), expr.clone())];
                        Some(self.column(&actions, block, node, &dependencies)?)
                    };
                    Ok(self.add(RawProof::MergeHead(
                        function.name.clone(),
                        dependencies[0].1,
                        dependencies[1].1,
                        evidence,
                        column,
                    )))
                }
                ResolvedNCommand::NormRule { rule } => {
                    let (premises, count) = self.premises(rule, &dependencies)?;
                    let bridges = self.evidence(&dependencies, count);
                    let original = self.rules.get(rule.name.as_str()).copied().unwrap_or(rule);
                    let column = self.column(&original.head.0, block, node, &dependencies)?;
                    Ok(self.add(RawProof::Rule(
                        rule.name.clone(),
                        premises,
                        bridges,
                        column as i64,
                    )))
                }
                ResolvedNCommand::CoreAction(source) => {
                    let original = self.actions.get(*action).copied().unwrap_or(source);
                    let conclusion = if self.graph.functions[&node.table].decl.role.is_global() {
                        HeadConclusion::Binding
                    } else {
                        HeadConclusion::Column(self.column(
                            from_ref(original),
                            block,
                            node,
                            &dependencies,
                        )?)
                    };
                    let bridges = self.evidence(&dependencies, 0);
                    Ok(self.add(RawProof::Action(*action, bridges, conclusion)))
                }
                ResolvedNCommand::CoreActions(actions) => {
                    let column = self.column(&actions.0, block, node, &dependencies)?;
                    let bridges = self.evidence(&dependencies, 0);
                    Ok(self.add(RawProof::Action(
                        *action,
                        bridges,
                        HeadConclusion::Column(column),
                    )))
                }
                _ => Err(fail("recorded effect has no source action")),
            },
            Origin::Subsume | Origin::Declaration => {
                Err(fail("a declaration has no equality conclusion"))
            }
        }
    }

    fn evidence(&self, dependencies: &[(&Derivation, RawProofId)], count: usize) -> HeadEvidence {
        let mut evidence = HeadEvidence::default();
        for (index, &(row, proof)) in dependencies.iter().enumerate() {
            if self.graph.functions[&row.table].decl.role.is_global() {
                let name = self
                    .graph
                    .backend
                    .base_values()
                    .unwrap::<S>(row.row[0])
                    .to_string();
                evidence.globals.push((name, proof));
            } else if index >= count {
                evidence.bridges.push(proof);
            }
        }
        evidence
    }

    fn collision(
        &mut self,
        node: &Derivation,
        premises: &[(&Derivation, RawProofId)],
        parent: bool,
    ) -> Result<RawProofId, Error> {
        let (old, old_proof) = premises[0];
        let (new, new_proof) = premises[1];
        let old_value = *old.row.last().unwrap();
        let new_value = *new.row.last().unwrap();
        let ((hi, hi_proof), (lo, lo_proof)) = if old_value > new_value {
            ((old, old_proof), (new, new_proof))
        } else {
            ((new, new_proof), (old, old_proof))
        };
        if node.table == old.table && node.site > 0 {
            return Ok(lo_proof);
        }
        assert_eq!(node.row[0], *hi.row.last().unwrap());
        assert_eq!(node.row[1], *lo.row.last().unwrap());
        Ok(if parent {
            let back = self.sym(hi_proof);
            self.add(RawProof::Trans(back, lo_proof))
        } else {
            let back = self.sym(lo_proof);
            self.add(RawProof::Trans(hi_proof, back))
        })
    }

    fn column(
        &mut self,
        actions: &[ResolvedAction],
        block: &Block,
        node: &Derivation,
        dependencies: &[(&Derivation, RawProofId)],
    ) -> Result<usize, Error> {
        let sites = self.sites.entry(block.command).or_insert_with(|| {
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
        let (run, position) = sites
            .get(node.site)
            .copied()
            .ok_or_else(|| fail("recorded site is outside its source head"))?;
        let proof = match position {
            HeadPosition::Built => HeadProof::Canonical,
            HeadPosition::Guest => HeadProof::GuestView,
            HeadPosition::Set => HeadProof::Canonical,
            HeadPosition::Union => {
                let (lhs, rhs) = union_inputs(self.graph, block, node.site, dependencies)?;
                if lhs >= rhs {
                    HeadProof::EdgeFromLhs
                } else {
                    HeadProof::EdgeFromRhs
                }
            }
            HeadPosition::Call => unreachable!(),
        };
        Ok(run.column(proof))
    }

    fn value_witness(&mut self, value: Value, sort: &ArcSort) -> Option<RawProofId> {
        if sort.is_eq_sort() || sort.is_eq_container_sort() {
            return None;
        }
        let term = RootExtractor::new()
            .extract(self.graph, &mut self.raw.term_dag, value, sort)
            .expect("base values and base containers reconstruct without equality lookup");
        Some(self.add(RawProof::Fiat(term, term)))
    }

    fn premises(
        &mut self,
        rule: &ResolvedRule,
        dependencies: &[(&Derivation, RawProofId)],
    ) -> Result<(Vec<RawProofId>, usize), Error> {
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
        for fact in &rule.body {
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
                let (row, proof) = dependencies[consumed];
                assert_eq!(row.table, function.name);
                consumed += 1;
                calls.insert(expr.to_string(), proof);
                outputs.insert(expr.to_string(), *row.row.last().unwrap());
                if !function.role.is_global() {
                    for (index, arg) in args.iter().enumerate() {
                        let projected = self
                            .value_witness(row.row[index], &function.input[index])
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
                self.value_witness(outputs[&expr.to_string()], function.output())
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
        for _ in 0..rule.body.len() {
            for fact in &rule.body {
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
        for fact in &rule.body {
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
        let recomputable = recomputable_premises(&rule.body, &|_| false);
        let mut result = Vec::new();
        for (fact, skip) in rule.body.iter().zip(recomputable) {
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
                let proof = self.body_expr(rule, expression, &calls, &anchors)?;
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
                        self.body_expr(rule, expr, &calls, &anchors)?
                    }
                    ResolvedFact::Eq(_, lhs, rhs) => {
                        let lhs = self.body_expr(rule, lhs, &calls, &anchors)?;
                        let rhs = self.body_expr(rule, rhs, &calls, &anchors)?;
                        let back = self.sym(lhs);
                        self.add(RawProof::Trans(back, rhs))
                    }
                    ResolvedFact::Fact(expr) => self.body_expr(rule, expr, &calls, &anchors)?,
                }
            };
            result.push(proof);
        }
        Ok((result, consumed))
    }

    fn body_expr(
        &mut self,
        rule: &ResolvedRule,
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
                            let child = self.body_expr(rule, arg, calls, anchors)?;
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
                    rule.name.clone(),
                    body_expr_index(&rule.body, expr).unwrap(),
                    bindings,
                ))
            }
            ResolvedExpr::Call(_, ResolvedCall::Primitive(_), args) => {
                let arguments = args
                    .iter()
                    .map(|arg| self.body_expr(rule, arg, calls, anchors))
                    .collect::<Result<_, _>>()?;
                self.add(RawProof::ProjPrim(
                    rule.name.clone(),
                    body_expr_index(&rule.body, expr).unwrap(),
                    arguments,
                ))
            }
            ResolvedExpr::Call(_, ResolvedCall::Values(_), _) => {
                return Err(fail("tuple source premise"));
            }
        })
    }
}

fn bind(expr: &Expr, value: Value, values: &mut HashMap<String, Value>) {
    if let Expr::Var(_, name) = expr {
        values.insert(name.clone(), value);
    }
}

fn union_inputs(
    graph: &EGraph,
    block: &Block,
    site: usize,
    dependencies: &[(&Derivation, RawProofId)],
) -> Result<(Value, Value), Error> {
    let mut values = HashMap::default();
    let mut read = 0;
    for fact in &block.query {
        if let Fact::Eq(_, output, Expr::Call(_, table, args)) = fact
            && graph.functions.contains_key(table)
        {
            let row = &dependencies[read].0.row;
            read += 1;
            for (arg, &value) in args.iter().zip(row) {
                bind(arg, value, &mut values);
            }
            bind(output, *row.last().unwrap(), &mut values);
        }
    }
    for _ in 0..block.query.len() {
        for fact in &block.query {
            if let Fact::Eq(_, left @ Expr::Var(_, l), right @ Expr::Var(_, r)) = fact
                && let Some(value) = values.get(l).or_else(|| values.get(r)).copied()
            {
                bind(left, value, &mut values);
                bind(right, value, &mut values);
            }
        }
    }
    let mut at = 0;
    for action in &block.actions {
        match action {
            Action::Let(_, name, Expr::Call(_, function, _)) if function.starts_with("intern-") => {
                values.insert(name.clone(), *dependencies[read].0.row.last().unwrap());
                read += 1;
                at += 1;
            }
            Action::Let(_, name, Expr::Call(_, function, _))
                if graph
                    .functions
                    .get(function)
                    .is_some_and(|function| function.decl.role.is_global()) =>
            {
                values.insert(name.clone(), *dependencies[read].0.row.last().unwrap());
                read += 1;
            }
            Action::Let(_, name, Expr::Var(_, old)) => {
                if let Some(value) = values.get(old).copied() {
                    values.insert(name.clone(), value);
                }
            }
            Action::Set(_, _, args, _) => {
                if at == site {
                    if let [Expr::Call(_, name, endpoints)] = args.as_slice()
                        && name == "ordering-max"
                        && let [Expr::Var(_, left), Expr::Var(_, right)] = endpoints.as_slice()
                    {
                        return Ok((values[left], values[right]));
                    }
                    return Err(fail("union record does not name ordered endpoints"));
                }
                at += 1;
            }
            _ => {}
        }
    }
    Err(fail("union record is outside its lowered block"))
}
