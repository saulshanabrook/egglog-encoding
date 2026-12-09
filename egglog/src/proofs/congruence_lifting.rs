#![doc = include_str!("congruence_lifting.md")]

use super::{
    flatten::flat_body,
    ground::fail,
    proof_builder::{ProofBuilder, reflexive_at_lhs, reflexive_at_rhs},
    proof_checker::{
        ProofCheckError, eval_expr, eval_merge_expr, gather_global_actions,
        is_container_side_condition, live_commands,
    },
    proof_format::{Justification, Proof, ProofId, Proposition},
    proof_head::{Firing, HeadPlan, HeadWalk},
    proof_support::{holds_sort, recomputable_premises},
    provenance::ActionList,
    provenance_extraction::{Derivation, Derivations},
};
use crate::{
    ArcSort, EGraph, Error, ResolvedCall, Term, TermDag, TermId, Value,
    ast::{
        Expr, FunctionSubtype, GenericAction, Literal, ResolvedAction, ResolvedExpr, ResolvedFact,
        ResolvedFunctionDecl, ResolvedNCommand, ResolvedRule, ResolvedVar,
        remove_globals::mentioned_globals,
    },
    congruence::{Origin, query::FlatFact},
    core::SpecializedPrimitive,
    typechecking::FuncType,
    util::{HEntry, HashMap, IndexMap},
};
use std::rc::Rc;
use std::slice::from_ref;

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

/// Evaluate the top-level let definitions in effect at the end of `program`,
/// in declaration order.
pub(in crate::proofs) fn global_bindings(
    program: &[ResolvedNCommand],
    dag: &mut TermDag,
) -> Result<HashMap<String, TermId>, ProofCheckError> {
    let mut bindings = HashMap::default();
    for command in live_commands(program) {
        if let ResolvedNCommand::CoreAction(GenericAction::Let(_, var, expr)) = command {
            let term = eval_expr("global_action", expr, dag, &bindings)?;
            bindings.insert(var.name.clone(), term);
        }
    }
    Ok(bindings)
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
    ) -> Box<dyn FnMut(&mut ProofBuilder, ProofId) -> Option<ProofId> + 'e> {
        let mut rest = self.bridges.iter().copied().skip(taken);
        Box::new(move |_, _| rest.next())
    }

    /// Each global's connector, from its term as written to the row binding it.
    fn connectors(&self, proofs: &mut ProofBuilder) -> HashMap<String, ProofId> {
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
    /// Each of `facts` in the flat form congruence lowering emits.
    query: Vec<FlatFact>,
    recomputable: Vec<bool>,
    /// The globals the rule mentions, in the order its lowered query reads
    /// them (see [`mentioned_globals`]).
    globals: Vec<ResolvedVar>,
}

/// The rules in effect at the end of `program`, by name.
pub(super) fn rules_by_name(program: &[ResolvedNCommand]) -> HashMap<&str, &ResolvedRule> {
    live_commands(program)
        .into_iter()
        .filter_map(|command| match command {
            ResolvedNCommand::NormRule { rule } => Some((rule.name.as_str(), rule)),
            _ => None,
        })
        .collect()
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
    proofs: &mut ProofBuilder,
) -> Result<Vec<ProofId>, Error> {
    let mut lifter = Lifter {
        graph,
        lists,
        origins,
        globals,
        derivations,
        lifted: Vec::with_capacity(derivations.nodes.len()),
        rules: rules_by_name(source),
        functions: live_commands(source)
            .into_iter()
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
    /// The furthest replay of each firing so far, by the firing's ID.
    walks: HashMap<Value, HeadWalk>,
}

impl<'a> Lifter<'a> {
    /// The proof of the row `node` derives. Its premises are already lifted.
    fn node(&mut self, proofs: &mut ProofBuilder, node: &Derivation) -> Result<ProofId, Error> {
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
            Origin::Rule(name) => self.rule(proofs, node, list, name),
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
        proofs: &mut ProofBuilder,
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
        proofs: &mut ProofBuilder,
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
                // Rebuilding the container traced the parent row of each
                // element it replaced.
                for traced in node.premises[node.reads..].iter().flatten() {
                    step = proofs.store.expand_congr_all(step, self.lifted[traced.0]);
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
            // The proof of a constructor's or a global's row is an equality
            // from its output; any other row's states the row.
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
        proofs: &mut ProofBuilder,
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
            HeadWalk::new(bindings),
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

    /// The source rule `name` fired.
    fn rule(
        &mut self,
        proofs: &mut ProofBuilder,
        node: &Derivation,
        list: &ActionList,
        name: &str,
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
        let matched = self.matched(proofs, rule, &flat, node, list)?;
        let (premises, substitution) = rule_premises(proofs, rule, &flat, &matched)?;
        let evidence = self.evidence(node, list, list.matches)?;

        let walk = self.walk(node, || {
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
        });
        // A global's value is in every substitution, so recording it in the
        // proof would only repeat the program.
        let mut recorded = substitution;
        recorded.retain(|var, _term| !globals.contains_key(var));
        let bridges = evidence.bridges_after(walk.bridges_taken());
        let mut firing = Firing::new(&rule.name, &plan, walk, premises, recorded, bridges);
        firing.connectors(evidence.connectors(proofs));
        let proof = firing.column(proofs, column);
        self.walks.insert(node.firing, firing.into_walk());
        Ok(proof)
    }

    /// The top-level action at index `action` ran.
    fn action(
        &mut self,
        proofs: &mut ProofBuilder,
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
        let walk = self.walk(node, || {
            let mut bindings = HashMap::default();
            source.visit_vars(&mut |_, var| {
                if let Some(&term) = globals.get(&var.name) {
                    bindings.insert(var.name.clone(), term);
                }
            });
            bindings
        });
        let bridges = evidence.bridges_after(walk.bridges_taken());
        let mut firing = Firing::global(action, &plan, walk, bridges);
        firing.connectors(evidence.connectors(proofs));
        let proof = match column {
            Some(column) => firing.column(proofs, column),
            None => firing.binding(proofs),
        };
        self.walks.insert(node.firing, firing.into_walk());
        Ok(proof)
    }

    /// The walk of the firing `node` belongs to: the one the last row of the
    /// same firing left behind, or a new one over the bindings `seed` gives.
    fn walk(
        &mut self,
        node: &Derivation,
        seed: impl FnOnce() -> HashMap<String, TermId>,
    ) -> HeadWalk {
        let carried = self.walks.remove(&node.firing);
        carried.unwrap_or_else(|| HeadWalk::new(seed()))
    }

    /// The plan of `actions`, the source head the action list `list` lowers.
    fn plan(&mut self, list: usize, actions: &[ResolvedAction]) -> Rc<HeadPlan> {
        if let Some(plan) = self.plans.get(&list) {
            return plan.clone();
        }
        let plan = Rc::new(HeadPlan::new(actions));
        self.plans.insert(list, plan.clone());
        plan
    }

    fn flat_body(&mut self, rule: &'a ResolvedRule) -> Rc<FlatBody> {
        let globals = self.globals;
        self.bodies
            .entry(rule.name.as_str())
            .or_insert_with(|| {
                let facts = flat_body(rule);
                // These names occur in no proof.
                let mut generated = 0usize;
                let mut fresh = || {
                    generated += 1;
                    format!("@query-{generated}")
                };
                let query = facts.iter().map(|fact| FlatFact::new(fact, &mut fresh));
                let query = query.collect();
                let recomputable = recomputable_premises(&facts, &|var| globals.contains_key(var));
                let globals = mentioned_globals(&facts, &rule.head);
                Rc::new(FlatBody {
                    facts,
                    query,
                    recomputable,
                    globals,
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
        proofs: &mut ProofBuilder,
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
                plain_term(
                    self.graph,
                    &mut proofs.store.term_dag,
                    node.vars[position],
                    sort,
                )
            }
            Expr::Call(..) => unreachable!("lowered query atoms are flat"),
        };
        Some(proofs.fiat(term, term))
    }

    /// The proof of each fact of `flat`, `rule`'s flat body, that lifting
    /// does not recompute, from the rows a firing matched.
    ///
    /// The lowered rule matches the row binding each of `flat`'s globals, then
    /// the row of each function call of `flat.query`, in order.
    fn matched(
        &mut self,
        proofs: &mut ProofBuilder,
        rule: &ResolvedRule,
        flat: &FlatBody,
        node: &Derivation,
        list: &ActionList,
    ) -> Result<Vec<ProofId>, Error> {
        let mut matching = Matching::default();
        let mut consumed = 0;
        // The next row the firing matched, and its proof.
        let mut next_row = |lifted: &[ProofId]| {
            let row = &list.reads[consumed];
            let proof = node.premises[consumed]
                .map(|premise| lifted[premise.0])
                .ok_or_else(|| fail("a matched row has no derivation"))?;
            consumed += 1;
            Ok::<_, Error>((row, proof))
        };
        for global in &flat.globals {
            let (row, proof) = next_row(&self.lifted)?;
            if !self.graph.functions[&row.table].decl.role.is_global() {
                return Err(fail(format!(
                    "rule {} does not read {} where expected",
                    rule.name, global.name
                )));
            }
            let value =
                self.value_witness(proofs, node, list, row.row.last().unwrap(), &global.sort);
            if value.is_none() {
                matching.globals.insert(global.name.as_str(), proof);
            }
            // The row proves the global's class equals its definition, the
            // term the rule's facts mean by it.
            let anchor = value.unwrap_or(proof);
            matching.anchors.insert(global.name.as_str(), anchor);
        }
        for fact in &flat.query {
            for (bound, call) in &fact.calls {
                let ResolvedExpr::Call(_, ResolvedCall::Func(function), operands) = call else {
                    continue;
                };
                let (row, proof) = next_row(&self.lifted)?;
                assert_eq!(row.table, function.name);
                matching.rows.insert(bound.name.as_str(), proof);
                // The row's columns hold the call's operands, then what the
                // fact equates the call with unless that matched a row too.
                let output = fact
                    .equated(bound)
                    .filter(|output| !matches_row(fact, output));
                let columns = operands.iter().map(Some).chain([output]);
                let sorts = function.input.iter().chain(&function.outputs);
                for (index, (column, sort)) in columns.zip(sorts).enumerate() {
                    if let Some(ResolvedExpr::Var(_, column)) = column
                        && let HEntry::Vacant(anchor) = matching.anchors.entry(column.name.as_str())
                    {
                        let witness = self.value_witness(proofs, node, list, &row.row[index], sort);
                        anchor.insert(
                            witness.unwrap_or_else(|| column_proof(proofs, function, proof, index)),
                        );
                    }
                }
            }
        }
        debug_assert_eq!(consumed, list.matches);
        // A variable no row holds takes the anchor of a variable a fact
        // equates it with.
        let mut spread = true;
        while spread {
            spread = false;
            for fact in &flat.query {
                let ResolvedFact::Eq(_, ResolvedExpr::Var(_, left), ResolvedExpr::Var(_, right)) =
                    &fact.fact
                else {
                    continue;
                };
                let (left, right) = (left.name.as_str(), right.name.as_str());
                if matching.rows.contains_key(left) || matching.rows.contains_key(right) {
                    continue;
                }
                let anchored = |name| matching.anchors.contains_key(name);
                let (from, to) = match (anchored(left), anchored(right)) {
                    (true, false) => (left, right),
                    (false, true) => (right, left),
                    _ => continue,
                };
                // A global's own anchor ends at its definition; anything equal
                // to the global is the global's class, whose term its row
                // proof starts at.
                let mut proof = matching.anchors[from];
                if matching.globals.contains_key(from) {
                    proof = reflexive_at_lhs(proofs, proof);
                }
                matching.anchors.insert(to, proof);
                spread = true;
            }
        }
        let mut result = Vec::new();
        let facts = flat.facts.iter().zip(&flat.query).zip(&flat.recomputable);
        for ((source, fact), &recomputable) in facts {
            if recomputable {
                continue;
            }
            if is_container_side_condition(source) {
                result.push(proofs.side_condition());
                continue;
            }
            let query = &flat.query;
            let proof = match (source, &fact.fact) {
                (
                    ResolvedFact::Eq(_, ResolvedExpr::Call(_, _, args), _),
                    ResolvedFact::Eq(_, call, value),
                ) if is_custom_func_fact(source) => {
                    let mut row = matching.side(proofs, rule, query, fact, call)?;
                    if let ResolvedExpr::Var(_, value) = value
                        && let Some(&global) = matching.globals.get(value.name.as_str())
                    {
                        row = proofs.congr(row, args.len(), global);
                    }
                    row
                }
                (_, ResolvedFact::Eq(_, lhs, rhs)) => {
                    let lhs = matching.side(proofs, rule, query, fact, lhs)?;
                    let rhs = matching.side(proofs, rule, query, fact, rhs)?;
                    let back = proofs.sym(lhs);
                    proofs.trans(back, rhs)
                }
                (_, ResolvedFact::Fact(expr)) => matching.side(proofs, rule, query, fact, expr)?,
            };
            result.push(proof);
        }
        Ok(result)
    }
}

/// What the rows a firing matched prove about its rule's flat query.
#[derive(Default)]
struct Matching<'a> {
    /// The row each function call matched, by the variable bound to the call.
    rows: HashMap<&'a str, ProofId>,
    /// A proof ending at the term of each other variable, by its name.
    anchors: HashMap<&'a str, ProofId>,
    /// The row binding each global whose value is not a plain base value, by
    /// the global's name. It proves the global's class equals its definition.
    globals: HashMap<&'a str, ProofId>,
    /// The variables whose anchors are being computed.
    computing: Vec<&'a str>,
}

impl<'a> Matching<'a> {
    /// A proof ending at the term `side` matched. `side` is a side of `fact`,
    /// one of `rule`'s flat `query`, or an operand of one of its calls.
    fn side(
        &mut self,
        proofs: &mut ProofBuilder,
        rule: &ResolvedRule,
        query: &'a [FlatFact],
        fact: &'a FlatFact,
        side: &'a ResolvedExpr,
    ) -> Result<ProofId, Error> {
        let var = match side {
            ResolvedExpr::Lit(_, value) => {
                let term = proofs.store.term_dag.lit(value.clone());
                return Ok(proofs.fiat(term, term));
            }
            ResolvedExpr::Var(_, var) => var,
            ResolvedExpr::Call(..) => unreachable!("a flat fact applies calls to no calls"),
        };
        let (primitive, operands) = match fact.call(side) {
            None => return self.variable(proofs, rule, query, var),
            Some(ResolvedExpr::Call(_, ResolvedCall::Func(_), operands)) => {
                let mut proof = self.rows[var.name.as_str()];
                // The row holds a global's class; the fact means its definition.
                for (index, operand) in operands.iter().enumerate() {
                    if let ResolvedExpr::Var(_, operand) = operand
                        && let Some(&global) = self.globals.get(operand.name.as_str())
                    {
                        proof = proofs.congr(proof, index, global);
                    }
                }
                return Ok(proof);
            }
            Some(ResolvedExpr::Call(_, ResolvedCall::Primitive(primitive), operands)) => {
                (primitive, operands)
            }
            Some(_) => return Err(fail("tuple source premise")),
        };
        if let Some(&anchor) = self.anchors.get(var.name.as_str()) {
            return Ok(anchor);
        }
        if primitive.output().name() == "Unit" {
            let term = proofs.store.term_dag.lit(Literal::Unit);
            return Ok(proofs.fiat(term, term));
        }
        let arguments = operands
            .iter()
            .map(|operand| self.side(proofs, rule, query, fact, operand))
            .collect::<Result<Vec<_>, _>>()?;
        applied(proofs, rule, primitive, &arguments)
    }

    /// A proof ending at the term of `var`, a variable of `rule`'s flat
    /// `query` that no call is bound to.
    fn variable(
        &mut self,
        proofs: &mut ProofBuilder,
        rule: &ResolvedRule,
        query: &'a [FlatFact],
        var: &'a ResolvedVar,
    ) -> Result<ProofId, Error> {
        let name = var.name.as_str();
        if let Some(&anchor) = self.anchors.get(name) {
            return Ok(anchor);
        }
        // No row holds the variable. A fact that equates it with a literal or
        // a primitive computes it.
        if !self.computing.contains(&name) {
            self.computing.push(name);
            let computed = query.iter().find_map(|fact| {
                let value = fact.equated(var)?;
                let computes = match fact.call(value) {
                    None => matches!(value, ResolvedExpr::Lit(..)),
                    Some(call) => {
                        matches!(call, ResolvedExpr::Call(_, ResolvedCall::Primitive(_), _))
                    }
                };
                if !computes {
                    return None;
                }
                self.side(proofs, rule, query, fact, value).ok()
            });
            self.computing.pop();
            if let Some(value) = computed {
                let anchor = reflexive_at_lhs(proofs, value);
                self.anchors.insert(name, anchor);
                return Ok(anchor);
            }
        }
        Err(fail(format!("no premise binds {name}")))
    }
}

/// Whether `operand` is bound to a function call of `fact`, which matched a
/// row.
fn matches_row(fact: &FlatFact, operand: &ResolvedExpr) -> bool {
    matches!(
        fact.call(operand),
        Some(ResolvedExpr::Call(_, ResolvedCall::Func(_), _))
    )
}

/// A proof ending at the term in column `index` of the row `proof` proves
/// `function` has.
fn column_proof(
    proofs: &mut ProofBuilder,
    function: &FuncType,
    proof: ProofId,
    index: usize,
) -> ProofId {
    // A constructor's row is an equality from its output.
    if index == function.input.len() && function.subtype == FunctionSubtype::Constructor {
        reflexive_at_lhs(proofs, proof)
    } else {
        proofs.push_projection(proof, index)
    }
}

/// A proof ending at the value `primitive` has in `rule`'s body, from the
/// proofs ending at its arguments. A value read out of a container is proved
/// to exist; any other needs no premise.
fn applied(
    proofs: &mut ProofBuilder,
    rule: &ResolvedRule,
    primitive: &SpecializedPrimitive,
    arguments: &[ProofId],
) -> Result<ProofId, Error> {
    let terms: Vec<TermId> = arguments
        .iter()
        .map(|id| proofs.store.get(*id).rhs())
        .collect();
    let name = &rule.name;
    let validator = primitive.validator().unwrap_or_else(|| {
        panic!(
            "primitive {} has no validator; proof support gates this",
            primitive.name()
        )
    });
    let element = validator(&mut proofs.store.term_dag, &terms).ok_or_else(|| {
        fail(format!(
            "validator for {} rejected its argument terms in rule {name}",
            primitive.name()
        ))
    })?;
    if !primitive.output().is_eq_sort() {
        return Ok(proofs.fiat(element, element));
    }
    // The resolved signature identifies the one argument whose sort can
    // hold the result. An unrelated argument term may contain the same
    // child, so term occurrence alone is not provenance.
    let container = primitive
        .input()
        .iter()
        .position(|sort| holds_sort(sort, primitive.output().name()))
        .expect("proof support should have found one container for a primitive projection");
    let path = proofs
        .store
        .projection_path_to_descendant(terms[container], element)
        .unwrap_or_else(|| {
            panic!(
                "primitive projection: {} in rule {name} read {} out of no descendant of \
                 container argument {container}",
                primitive.name(),
                proofs.store.term_dag.to_string(element)
            )
        });
    let mut projected = arguments[container];
    for child in path {
        projected = proofs.push_projection(projected, child);
    }
    Ok(projected)
}

/// The term of `value`, a plain value of `sort`: a base value, or a container
/// of plain values.
fn plain_term(graph: &EGraph, dag: &mut TermDag, value: Value, sort: &ArcSort) -> TermId {
    if !sort.is_container_sort() {
        return sort.reconstruct_termdag_base(graph.backend.base_values(), value, dag);
    }
    let containers = graph.backend.container_values();
    let elements = sort
        .inner_values(containers, value)
        .into_iter()
        .map(|(sort, value)| plain_term(graph, dag, value, &sort))
        .collect();
    sort.reconstruct_termdag_container(containers, value, dag, elements)
}

/// The column of `plan`'s head holding the proof of the row `node` derives.
fn column(plan: &HeadPlan, node: &Derivation) -> Result<usize, Error> {
    plan.write(node.write)
        .map(|run| run.row(node.swapped))
        .ok_or_else(|| fail("recorded write is outside its source head"))
}

/// The two rows a merge collided on end at the view terms
/// `f(inputs.., output)`: the view head, the shared inputs, and the two
/// outputs.
fn merge_premise_view(
    proofs: &ProofBuilder,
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

/// The premise of a [`recomputable_premises`] fact: a fact needing no
/// premise, over the base value `fact` evaluates to under `substitution`.
fn recomputed_premise(
    proofs: &mut ProofBuilder,
    rule_name: &str,
    fact: &ResolvedFact,
    substitution: &IndexMap<String, TermId>,
) -> ProofId {
    let bindings: HashMap<String, TermId> = substitution
        .iter()
        .map(|(var, term)| (var.clone(), *term))
        .collect();
    let mut eval = |expr: &ResolvedExpr| {
        eval_expr(rule_name, expr, &mut proofs.store.term_dag, &bindings).ok()
    };
    let (lhs, rhs) = match fact {
        ResolvedFact::Fact(expr) => {
            let term = eval(expr).unwrap_or_else(|| {
                panic!("rule {rule_name}: premise-free fact {fact} does not evaluate")
            });
            (term, term)
        }
        // Only one side need evaluate: the other is a variable this premise
        // binds, so it states the same term.
        ResolvedFact::Eq(_, lhs, rhs) => match (eval(lhs), eval(rhs)) {
            (Some(lhs), Some(rhs)) => (lhs, rhs),
            (Some(term), None) | (None, Some(term)) => (term, term),
            (None, None) => {
                panic!("rule {rule_name}: premise-free fact {fact} has no evaluable side")
            }
        },
    };
    proofs.fiat(lhs, rhs)
}

/// A firing's premise per fact of `flat`, `rule`'s flat body, and the
/// substitution they fix. Substitution entries come out in the order the
/// variables first occur in that body.
///
/// `matched` holds the premises of the facts that are not recomputable, in
/// body order. A recomputable fact's premise is rebuilt by evaluating the
/// fact against the bindings the earlier facts gave.
fn rule_premises(
    proofs: &mut ProofBuilder,
    rule: &ResolvedRule,
    flat: &FlatBody,
    matched: &[ProofId],
) -> Result<(Vec<ProofId>, IndexMap<String, TermId>), Error> {
    let mut matched = matched.iter();
    let mut substitution = IndexMap::default();
    let mut premises = Vec::with_capacity(flat.facts.len());
    for (fact, &recomputable) in flat.facts.iter().zip(&flat.recomputable) {
        let premise = if recomputable {
            recomputed_premise(proofs, &rule.name, fact, &substitution)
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
