#![doc = include_str!("lifting.md")]

use super::Origin;
use super::head::{Firing, HeadPlan, HeadWalk};
use crate::{
    ArcSort, EGraph, Error, ResolvedCall, Term, TermDag, TermId, Value,
    ast::{
        Expr, FunctionSubtype, Literal, ResolvedAction, ResolvedExpr, ResolvedFact, ResolvedRule,
    },
    core::SpecializedPrimitive,
    passes::{
        Lowered,
        flatten::flat::{FlatFact, reads_table},
        globals::read_variable,
        provenance::{
            ActionList,
            extraction::{Derivation, Derivations},
        },
    },
    proofs::{
        ground::fail,
        proof_builder::{ProofBuilder, reflexive_at_lhs, reflexive_at_rhs},
        proof_checker::{eval_expr, is_container_side_condition},
        proof_format::{Justification, Proof, ProofId, Proposition},
        proof_support::{holds_sort, recomputable_premises},
    },
    typechecking::FuncType,
    util::{HEntry, HashMap, IndexMap},
};
use std::rc::Rc;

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

/// A rule as congruence lowering took it, and which facts of its query need
/// no premise (see [`recomputable_premises`]).
struct Body<'a> {
    rule: &'a ResolvedRule,
    recomputable: Vec<bool>,
}

/// Lift derivations of a lowered program to proofs about `source`, the
/// program congruence lowering took.
///
/// `lists` are the lowered program's recorded action lists, `origins` says
/// what a firing of each means, and `graph` ran the lowered program. Returns
/// the proof of each derivation, in order. A rule step binds the variable of
/// each fact that reads a global to the term the global is defined as.
pub(crate) fn lift(
    graph: &EGraph,
    source: &Lowered,
    pass: usize,
    lists: &[ActionList],
    origins: &[Option<Origin>],
    derivations: &Derivations,
    proofs: &mut ProofBuilder,
) -> Result<Vec<ProofId>, Error> {
    let mut lifter = Lifter {
        graph,
        source,
        pass,
        lists,
        origins,
        derivations,
        lifted: Vec::with_capacity(derivations.nodes.len()),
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
    source: &'a Lowered<'a>,
    /// The index of congruence lowering in the pass list.
    pass: usize,
    lists: &'a [ActionList],
    origins: &'a [Option<Origin>],
    derivations: &'a Derivations,
    /// The proof of each derivation lifted so far.
    lifted: Vec<ProofId>,
    /// The plan of the head each action list lowers, by the list's number.
    plans: HashMap<usize, Rc<HeadPlan>>,
    bodies: HashMap<&'a str, Rc<Body<'a>>>,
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
            Origin::Merge(function) => self.merge(proofs, node, function),
            Origin::Rule(name) => self.rule(proofs, node, list, name),
            Origin::Action(action) => self.action(proofs, node, *action),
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
        function: &String,
    ) -> Result<ProofId, Error> {
        let merge = self.source.merge(self.pass, function);
        let merge = merge.ok_or_else(|| fail(format!("no source merge for {function}")))?;
        let plan = self.plan(node.list, || {
            let result = ResolvedAction::Expr(merge.result.span(), merge.result.clone());
            merge.actions.iter().cloned().chain([result]).collect()
        });
        // The merge expression wrote the row unless it is the function's own.
        let column = if self.table(node) == function {
            None
        } else {
            Some(column(&plan, node)?)
        };
        let [old, new] = self.two_premises(node)?;
        let old = reflexive_at_rhs(proofs, old);
        let new = reflexive_at_rhs(proofs, new);
        let (head, mut inputs, old_value, new_value) = merge_premise_view(proofs, old, new);
        let bindings = [("old".to_owned(), old_value), ("new".to_owned(), new_value)];
        let mut firing = Firing::new(
            function,
            &plan,
            HeadWalk::new(bindings.into_iter().collect()),
            Vec::new(),
            IndexMap::default(),
            self.bridges(node, 2, 0),
        );
        firing.merge(function.clone(), old, new);
        if let Some(column) = column {
            return Ok(firing.column(proofs, column));
        }
        let (value, connector) = firing.result(proofs).ok_or_else(|| {
            fail(format!(
                "the merge of {function} read rows it did not record"
            ))
        })?;
        let output = inputs.len();
        inputs.push(value);
        let term = proofs.store.term_dag.app(head, inputs);
        let own = proofs.store.id_to_proof.push(Proof::new(
            Proposition::new(term, term),
            Justification::MergeFn {
                function: function.clone(),
                old_proof: old,
                new_proof: new,
            },
        ));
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
        name: &'a str,
    ) -> Result<ProofId, Error> {
        let body = self.body(name)?;
        let plan = self.plan(node.list, || body.rule.head.0.clone());
        let column = column(&plan, node)?;
        let (matched, connectors) = self.matched(proofs, &body, node, list)?;
        let (premises, substitution) = rule_premises(proofs, &body, &matched)?;
        let walk = self.walk(node, || {
            let bindings = substitution.iter();
            bindings.map(|(var, term)| (var.clone(), *term)).collect()
        });
        let bridges = self.bridges(node, list.matches, walk.bridges_taken());
        let mut firing = Firing::new(name, &plan, walk, premises, substitution, bridges);
        firing.connectors(connectors);
        let proof = firing.column(proofs, column);
        self.walks.insert(node.firing, firing.into_walk());
        Ok(proof)
    }

    /// The top-level action at index `action` ran.
    fn action(
        &mut self,
        proofs: &mut ProofBuilder,
        node: &Derivation,
        action: usize,
    ) -> Result<ProofId, Error> {
        let actions = self.source.action(self.pass, action);
        let actions = actions.ok_or_else(|| fail(format!("no source action {action}")))?;
        let plan = self.plan(node.list, || actions.to_vec());
        let column = column(&plan, node)?;
        let walk = self.walk(node, HashMap::default);
        let bridges = self.bridges(node, 0, walk.bridges_taken());
        let mut firing = Firing::global(action, &plan, walk, bridges);
        let proof = firing.column(proofs, column);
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

    /// The plan of the head the action list `list` lowers, which `actions`
    /// gives.
    fn plan(&mut self, list: usize, actions: impl FnOnce() -> Vec<ResolvedAction>) -> Rc<HeadPlan> {
        let plan = self.plans.entry(list);
        plan.or_insert_with(|| Rc::new(HeadPlan::new(actions())))
            .clone()
    }

    fn body(&mut self, name: &'a str) -> Result<Rc<Body<'a>>, Error> {
        if let Some(body) = self.bodies.get(name) {
            return Ok(body.clone());
        }
        let rule = self.source.rule(self.pass, name);
        let rule = rule.ok_or_else(|| fail(format!("no source rule {name}")))?;
        let recomputable = recomputable_premises(&rule.body);
        let body = Rc::new(Body { rule, recomputable });
        self.bodies.insert(name, body.clone());
        Ok(body)
    }

    /// A supply of the proofs of the rows a firing's actions looked up, for
    /// [`Firing::new`]. The firing's query matched `matches` rows, and an
    /// earlier walk took the first `taken` lookups.
    fn bridges(
        &self,
        node: &Derivation,
        matches: usize,
        taken: usize,
    ) -> Box<dyn FnMut(&mut ProofBuilder, Option<ProofId>) -> Option<ProofId>> {
        let lookups = node.premises[matches..node.reads].iter().flatten();
        let rest: Vec<ProofId> = lookups.skip(taken).map(|id| self.lifted[id.0]).collect();
        let mut rest = rest.into_iter();
        Box::new(move |_, _| rest.next())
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

    /// The proof of each fact of `body`'s query that lifting does not
    /// recompute, from the rows a firing matched, and the connector of each
    /// variable bound to a global's e-class: from the term the global is
    /// defined as to that e-class.
    ///
    /// The lowered rule matches the row of each fact that reads a table, in
    /// order.
    fn matched(
        &mut self,
        proofs: &mut ProofBuilder,
        body: &Body,
        node: &Derivation,
        list: &ActionList,
    ) -> Result<(Vec<ProofId>, HashMap<String, ProofId>), Error> {
        let rule = body.rule;
        let mut matching = Matching::default();
        // The proof of the row each fact matched, if it reads a table.
        let mut rows = Vec::with_capacity(rule.body.len());
        let mut consumed = 0;
        for fact in &rule.body {
            let FlatFact::Read {
                head: ResolvedCall::Func(function),
                args,
                output,
            } = FlatFact::new(fact, reads_table)
            else {
                rows.push(None);
                continue;
            };
            let row = &list.reads[consumed];
            let proof = node.premises[consumed]
                .map(|premise| self.lifted[premise.0])
                .ok_or_else(|| fail("a matched row has no derivation"))?;
            consumed += 1;
            // A table of globals can be named differently each time a
            // program is lowered.
            assert!(function.role.is_global() || row.table == function.name);
            rows.push(Some(proof));
            let columns = args.iter().map(Some).chain([output]);
            let sorts = function.input.iter().chain(&function.outputs);
            for (index, (column, sort)) in columns.zip(sorts).enumerate() {
                let Some(ResolvedExpr::Var(_, column)) = column else {
                    continue;
                };
                let name = column.name.as_str();
                let HEntry::Vacant(anchor) = matching.anchors.entry(name) else {
                    continue;
                };
                let witness = self.value_witness(proofs, node, list, &row.row[index], sort);
                anchor.insert(match witness {
                    Some(witness) => witness,
                    // The row proves the global's e-class equals the term the
                    // global is defined as, which the variable stands for.
                    None if function.role.is_global() => {
                        matching.globals.insert(name, proof);
                        proof
                    }
                    None => column_proof(proofs, function, proof, index),
                });
            }
        }
        debug_assert_eq!(consumed, list.matches);
        // A variable no row holds takes the anchor of a variable a fact
        // equates it with.
        let mut spread = true;
        while spread {
            spread = false;
            for fact in &rule.body {
                let ResolvedFact::Eq(_, ResolvedExpr::Var(_, left), ResolvedExpr::Var(_, right)) =
                    fact
                else {
                    continue;
                };
                let (left, right) = (left.name.as_str(), right.name.as_str());
                let anchored = |name| matching.anchors.contains_key(name);
                let (from, to) = match (anchored(left), anchored(right)) {
                    (true, false) => (left, right),
                    (false, true) => (right, left),
                    _ => continue,
                };
                let proof = matching
                    .held(proofs, from)
                    .expect("the variable has an anchor");
                matching.anchors.insert(to, proof);
                spread = true;
            }
        }
        let mut result = Vec::new();
        let facts = rule.body.iter().zip(rows).zip(&body.recomputable);
        for ((fact, row), &recomputable) in facts {
            if recomputable {
                continue;
            }
            if is_container_side_condition(fact) {
                result.push(proofs.side_condition());
                continue;
            }
            if let Some(bound) = read_variable(fact) {
                // The fact binds its variable to a global's row, which holds
                // the term the variable stands for.
                let held = proofs.store.get(matching.anchors[bound]).rhs();
                result.push(global_row(proofs, fact, held));
                continue;
            }
            let proof = match fact {
                ResolvedFact::Eq(_, call @ ResolvedExpr::Call(_, _, args), value)
                    if is_custom_func_fact(fact) =>
                {
                    let mut row = matching.side(proofs, rule, row, call, None)?;
                    if let ResolvedExpr::Var(_, value) = value
                        && let Some(&global) = matching.globals.get(value.name.as_str())
                    {
                        row = proofs.congr(row, args.len(), global);
                    }
                    row
                }
                ResolvedFact::Eq(_, lhs, rhs) => {
                    let from = matching.side(proofs, rule, row, lhs, Some(rhs))?;
                    let to = matching.side(proofs, rule, row, rhs, Some(lhs))?;
                    let back = proofs.sym(from);
                    proofs.trans(back, to)
                }
                ResolvedFact::Fact(expr) => matching.side(proofs, rule, row, expr, None)?,
            };
            result.push(proof);
        }
        let connectors = matching.globals.iter();
        let connectors = connectors
            .map(|(name, row)| ((*name).to_owned(), proofs.sym(*row)))
            .collect();
        Ok((result, connectors))
    }
}

/// What the rows a firing matched prove about its rule's query.
#[derive(Default)]
struct Matching<'a> {
    /// A proof ending at the term each variable stands for, by its name, for
    /// the variables matched rows hold and those facts equate with them.
    anchors: HashMap<&'a str, ProofId>,
    /// The same for each variable a literal or a primitive computes.
    computed: HashMap<&'a str, ProofId>,
    /// The row binding each variable that holds a global's e-class, by the
    /// variable's name. It proves the e-class equals the term the global is
    /// defined as.
    globals: HashMap<&'a str, ProofId>,
    /// The variables whose anchors are being computed.
    computing: Vec<&'a str>,
}

impl<'a> Matching<'a> {
    /// A proof ending at the term of the value `name` holds, if a matched row
    /// holds `name` or a fact equates it with a variable one holds.
    fn held(&self, proofs: &mut ProofBuilder, name: &str) -> Option<ProofId> {
        let anchor = *self.anchors.get(name)?;
        // A global's own anchor ends at its definition; anything equal to
        // the global is the global's class, whose term its row proof starts
        // at.
        Some(if self.globals.contains_key(name) {
            reflexive_at_lhs(proofs, anchor)
        } else {
            anchor
        })
    }

    /// A proof ending at the term `side` matched. `side` is a side of a fact
    /// of `rule`'s query, `row` proves the row the fact matched, if it reads
    /// a table, and `equated` is the fact's other side, if it has one.
    fn side(
        &mut self,
        proofs: &mut ProofBuilder,
        rule: &'a ResolvedRule,
        row: Option<ProofId>,
        side: &'a ResolvedExpr,
        equated: Option<&'a ResolvedExpr>,
    ) -> Result<ProofId, Error> {
        let call = match side {
            ResolvedExpr::Lit(_, value) => {
                let term = proofs.store.term_dag.lit(value.clone());
                return Ok(proofs.fiat(term, term));
            }
            ResolvedExpr::Var(_, var) => return self.variable(proofs, rule, var.name.as_str()),
            ResolvedExpr::Call(_, head, args) => (head, args),
        };
        let (primitive, args) = match call {
            (ResolvedCall::Func(_), args) => {
                let mut proof = row.expect("a fact that reads a table matched a row");
                // The row holds a global's class; the fact means its definition.
                for (index, arg) in args.iter().enumerate() {
                    if let ResolvedExpr::Var(_, arg) = arg
                        && let Some(&global) = self.globals.get(arg.name.as_str())
                    {
                        proof = proofs.congr(proof, index, global);
                    }
                }
                return Ok(proof);
            }
            (ResolvedCall::Primitive(primitive), args) => (primitive, args),
            (ResolvedCall::Values(_), _) => return Err(fail("tuple source premise")),
        };
        // A variable a row holds already stands for the value.
        if let Some(ResolvedExpr::Var(_, equated)) = equated
            && let Some(held) = self.held(proofs, &equated.name)
        {
            return Ok(held);
        }
        if primitive.output().name() == "Unit" {
            let term = proofs.store.term_dag.lit(Literal::Unit);
            return Ok(proofs.fiat(term, term));
        }
        let arguments = args
            .iter()
            .map(|arg| self.side(proofs, rule, None, arg, None))
            .collect::<Result<Vec<_>, _>>()?;
        applied(proofs, rule, primitive, &arguments)
    }

    /// A proof ending at the term the variable `name` of `rule`'s query
    /// stands for.
    fn variable(
        &mut self,
        proofs: &mut ProofBuilder,
        rule: &'a ResolvedRule,
        name: &'a str,
    ) -> Result<ProofId, Error> {
        let anchor = self.anchors.get(name).or_else(|| self.computed.get(name));
        if let Some(&anchor) = anchor {
            return Ok(anchor);
        }
        // No row holds the variable. A fact computes it by equating it with
        // a literal, a primitive call, or a variable another fact computes.
        if !self.computing.contains(&name) {
            self.computing.push(name);
            let computed = rule.body.iter().find_map(|fact| {
                let value = computed_from(fact, name)?;
                self.side(proofs, rule, None, value, None).ok()
            });
            self.computing.pop();
            if let Some(value) = computed {
                let anchor = reflexive_at_lhs(proofs, value);
                self.computed.insert(name, anchor);
                return Ok(anchor);
            }
        }
        Err(fail(format!("no premise binds {name}")))
    }
}

/// The premise of `fact`, which reads the row of a global holding `held`:
/// the row itself, which the program after global lowering sets.
fn global_row(proofs: &mut ProofBuilder, fact: &ResolvedFact, held: TermId) -> ProofId {
    let ResolvedFact::Eq(_, ResolvedExpr::Call(_, table, key), _) = fact else {
        unreachable!("a fact reads a global by calling its table")
    };
    let [ResolvedExpr::Lit(_, name)] = key.as_slice() else {
        unreachable!("a global's row is keyed by its name")
    };
    let name = proofs.store.term_dag.lit(name.clone());
    let row = proofs
        .store
        .term_dag
        .app(table.name().into(), vec![name, held]);
    proofs.fiat(row, row)
}

/// The literal, primitive call, or other variable `fact` equates the variable
/// `name` with, if it does.
fn computed_from<'a>(fact: &'a ResolvedFact, name: &str) -> Option<&'a ResolvedExpr> {
    let ResolvedFact::Eq(_, lhs, rhs) = fact else {
        return None;
    };
    let named = |side: &ResolvedExpr| matches!(side, ResolvedExpr::Var(_, var) if var.name == name);
    let value = if named(lhs) {
        rhs
    } else if named(rhs) {
        lhs
    } else {
        return None;
    };
    let computes = matches!(
        value,
        ResolvedExpr::Lit(..)
            | ResolvedExpr::Var(..)
            | ResolvedExpr::Call(_, ResolvedCall::Primitive(_), _)
    );
    computes.then_some(value)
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

/// A firing's premise per fact of `body`'s query, and the substitution they
/// fix. Substitution entries come out in the order the variables first occur
/// in that query.
///
/// `matched` holds the premises of the facts that are not recomputable, in
/// query order. A recomputable fact's premise is rebuilt by evaluating the
/// fact against the bindings the earlier facts gave.
fn rule_premises(
    proofs: &mut ProofBuilder,
    body: &Body,
    matched: &[ProofId],
) -> Result<(Vec<ProofId>, IndexMap<String, TermId>), Error> {
    let rule = body.rule;
    let mut matched = matched.iter();
    let mut substitution = IndexMap::default();
    let mut premises = Vec::with_capacity(rule.body.len());
    for (fact, &recomputable) in rule.body.iter().zip(&body.recomputable) {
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
