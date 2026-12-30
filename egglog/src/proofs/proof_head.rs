//! Replay the head congruence lowering took to recover its equality
//! conclusions.
//!
//! [`HeadLayout`] numbers the conclusions of the head's actions and their
//! connectors; [`Firing`] reconstructs them from the query's substitution
//! and the rows the head read.

use crate::{
    TermId,
    ast::{Change, ResolvedAction, ResolvedExpr},
    core::ResolvedCall,
    proofs::{
        construct_into::is_constructor,
        flatten::flat::FlatAction,
        proof_builder::{ProofBuilder, RuleFiringId, SynthKey},
        proof_checker::eval_expr,
        proof_format::{Justification, Proof, ProofId, Proposition},
    },
    span,
    util::{HashMap, IndexMap},
};

/// Whether `head` is a table of global bindings.
fn binds_globals(head: &ResolvedCall) -> bool {
    matches!(head, ResolvedCall::Func(function) if function.role.is_global())
}

/// One proof a head's walk produces, naming what a column holds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum HeadProof {
    /// The head's own conclusion about the term written here.
    Own,
    /// That conclusion restated over the children's representatives.
    Canonical,
    /// The term as written equals the e-class the head interned it into.
    Connector,
    /// The conclusion of a `union` that builds a term into its other
    /// operand's e-class, stated with that operand first.
    IntoEdge,
    /// The view row such a `union` writes: the other operand's e-class equals
    /// the term over its children's representatives.
    IntoView,
    /// The row binding a global: its e-class equals the term the global is
    /// defined as.
    Binding,
    /// A `union`'s union-find edge — the `@UF` row's arrow from a term to its
    /// parent, proving `term = parent` — with the left operand as the term.
    /// Which operand that is comes out of the value ordering at run time, so the
    /// walk produces the edge both ways round.
    EdgeFromLhs,
    /// The same edge with the `union`'s right operand as the term.
    EdgeFromRhs,
}

/// The position of a flat action that produces proofs, which claims one
/// column per proof.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum HeadPosition {
    /// A term the head builds.
    Built,
    /// A `union` that builds a term into its other operand's e-class.
    Into,
    /// A call of a primitive.
    Call,
    /// A `union` of two variables.
    Union,
    /// A `set` of a function.
    Set,
    /// A `set` of a global's row.
    Bind,
    /// A `subsume`, which writes a row and concludes nothing.
    Subsume,
}

impl HeadPosition {
    /// The position of `action`, if it produces proofs.
    fn of(action: &ResolvedAction) -> Option<HeadPosition> {
        Some(match FlatAction::new(action) {
            FlatAction::Call { head, .. } if is_constructor(head) => HeadPosition::Built,
            // The row a global's read finds is recorded with the firing.
            FlatAction::Call { head, .. } if binds_globals(head) => return None,
            FlatAction::Call { .. } => HeadPosition::Call,
            FlatAction::Into { .. } => HeadPosition::Into,
            FlatAction::Union(..) => HeadPosition::Union,
            FlatAction::Set { head, .. } if binds_globals(head) => HeadPosition::Bind,
            FlatAction::Set { .. } => HeadPosition::Set,
            FlatAction::Change {
                change: Change::Subsume,
                ..
            } => HeadPosition::Subsume,
            FlatAction::Alias { .. }
            | FlatAction::Value(..)
            | FlatAction::Change { .. }
            | FlatAction::Panic => return None,
        })
    }

    /// The proofs this position produces, in the order the walk produces them.
    pub(crate) fn proofs(self) -> &'static [HeadProof] {
        use HeadProof::*;
        match self {
            HeadPosition::Built => &[Own, Canonical, Connector],
            HeadPosition::Into => &[Own, IntoEdge, IntoView],
            HeadPosition::Call => &[Own],
            HeadPosition::Union => &[Own, EdgeFromLhs, EdgeFromRhs],
            HeadPosition::Set => &[Own, Canonical],
            HeadPosition::Bind => &[Binding],
            HeadPosition::Subsume => &[],
        }
    }
}

/// The consecutive columns one position claims, one per proof in
/// [`HeadPosition::proofs`].
#[derive(Clone, Copy)]
pub(crate) struct HeadRun {
    position: HeadPosition,
    /// The run's first column.
    first: usize,
    /// The index of the action at this position.
    action: usize,
}

impl HeadRun {
    /// The column holding `proof`.
    pub(crate) fn column(self, proof: HeadProof) -> usize {
        let offset = self
            .position
            .proofs()
            .iter()
            .position(|held| *held == proof)
            .unwrap_or_else(|| panic!("a {:?} position holds no {proof:?}", self.position));
        self.first + offset
    }

    /// The column holding the proof of the row this position writes.
    /// `swapped` says a `union`'s right operand was the row's key.
    pub(crate) fn row(self, swapped: bool) -> usize {
        let proof = match self.position {
            HeadPosition::Built | HeadPosition::Set => HeadProof::Canonical,
            HeadPosition::Into => HeadProof::IntoView,
            HeadPosition::Bind => HeadProof::Binding,
            HeadPosition::Union if swapped => HeadProof::EdgeFromRhs,
            HeadPosition::Union => HeadProof::EdgeFromLhs,
            HeadPosition::Call => panic!("a call writes no row"),
            HeadPosition::Subsume => panic!("the row a subsume writes has no proof"),
        };
        self.column(proof)
    }
}

/// The columns of a head's positions, in order.
#[derive(Clone)]
pub(crate) struct HeadLayout {
    runs: Vec<HeadRun>,
}

impl HeadLayout {
    fn new(actions: &[ResolvedAction]) -> HeadLayout {
        let mut runs: Vec<HeadRun> = vec![];
        for (action, flat) in actions.iter().enumerate() {
            if let Some(position) = HeadPosition::of(flat) {
                let first = runs
                    .last()
                    .map_or(0, |run| run.first + run.position.proofs().len());
                runs.push(HeadRun {
                    position,
                    first,
                    action,
                });
            }
        }
        HeadLayout { runs }
    }

    /// The run of columns the walk's `position`th position claims.
    fn run(&self, position: usize) -> HeadRun {
        *self
            .runs
            .get(position)
            .unwrap_or_else(|| panic!("a head's walk has no position {position}"))
    }
}

/// A head as congruence lowering took it, and the layout used to reconstruct
/// its proofs.
pub(crate) struct HeadPlan {
    pub actions: Vec<ResolvedAction>,
    pub layout: HeadLayout,
}

impl HeadPlan {
    /// The plan of `actions`, which are flat.
    pub(crate) fn new(actions: Vec<ResolvedAction>) -> Self {
        HeadPlan {
            layout: HeadLayout::new(&actions),
            actions,
        }
    }

    /// The columns of the head's `index`th position that writes a row.
    pub(crate) fn write(&self, index: usize) -> Option<HeadRun> {
        self.layout
            .runs
            .iter()
            .filter(|run| run.position != HeadPosition::Call)
            .nth(index)
            .copied()
    }

    /// The index of the action that produced the proof at `column`.
    pub(crate) fn action_at(&self, column: usize) -> usize {
        let run = self
            .layout
            .runs
            .iter()
            .find(|run| (run.first..run.first + run.position.proofs().len()).contains(&column))
            .expect("the head column was evaluated");
        run.action
    }
}

/// The row a `set` writes, as a call the head can evaluate: a custom function
/// stores its output as the last argument.
fn set_row_expr(func: &ResolvedCall, args: &[ResolvedExpr], value: &ResolvedExpr) -> ResolvedExpr {
    let mut row = args.to_vec();
    row.push(value.clone());
    ResolvedExpr::Call(span!(), func.clone(), row)
}

/// How far a rule head's walk has got, and everything it produced on the way.
///
/// A head is replayed once for each row of a firing whose proof is wanted.
/// Each replay goes only as far as that row's bridges reach and leaves its
/// walk for the next, which carries on from there. What a walk holds is what
/// a replay of the whole head would have produced this far.
#[derive(Clone, Default)]
pub(crate) struct HeadWalk {
    /// Interned lazily at the first own conclusion and retained by continuations.
    /// Like `proofs`, this identity belongs to the lifting arena the walk replays into.
    firing: Option<RuleFiringId>,
    /// The action to carry on at.
    next_action: usize,
    /// How many of the layout's positions the walk has reached.
    next_position: usize,
    /// How many bridges the walk has taken from the row's supply.
    bridges_taken: usize,
    /// The columns filled so far. `None` at a column the walk numbers but the
    /// head produces no proof for.
    proofs: Vec<Option<ProofId>>,
    /// What the head's variables stand for, as the walk binds them.
    bindings: HashMap<String, TermId>,
    /// A variable holding a term the head built -> that term's connector.
    connectors: HashMap<String, ProofId>,
}

impl HeadWalk {
    /// A walk yet to start. `bindings` must resolve every variable the head
    /// reads: the globals and the body's substitution.
    pub(crate) fn new(bindings: HashMap<String, TermId>) -> Self {
        HeadWalk {
            bindings,
            ..HeadWalk::default()
        }
    }

    /// How far into the head this walk got.
    #[cfg(test)]
    pub(crate) fn reaches(&self) -> usize {
        self.next_action
    }

    /// How many bridges the walk took, which is where a row carrying on from it
    /// starts taking from its own supply.
    pub(crate) fn bridges_taken(&self) -> usize {
        self.bridges_taken
    }

    /// Where the walk stands, to come back to with [`Self::rewind`].
    fn mark(&self) -> ActionStart {
        ActionStart {
            action: self.next_action,
            position: self.next_position,
            bridges: self.bridges_taken,
            columns: self.proofs.len(),
        }
    }

    /// Undo everything the walk did after `mark`. The bindings and connectors it
    /// wrote are left alone: an action rewrites its own before anything reads
    /// them, and the actions after it are unreached either way.
    fn rewind(&mut self, mark: ActionStart) {
        self.next_action = mark.action;
        self.next_position = mark.position;
        self.bridges_taken = mark.bridges;
        self.proofs.truncate(mark.columns);
    }
}

/// The action boundary a walk can be put back to.
#[derive(Clone, Copy, Default)]
struct ActionStart {
    action: usize,
    position: usize,
    bridges: usize,
    columns: usize,
}

/// One firing of a rule head, and the flat array of proofs replaying it
/// produces.
///
/// Each position of the walk fills the run of columns [`HeadLayout`] gives it,
/// in the order [`HeadPosition::proofs`] lists them. The array lives in a
/// [`HeadWalk`], which the replay for one row of the firing hands on to the
/// next.
pub(crate) struct Firing<'a> {
    rule_name: &'a str,
    global_action: Option<usize>,
    merge: Option<(String, ProofId, ProofId)>,
    /// The term the head's last expression evaluates to, and its connector
    /// when it holds a term the head built.
    result: Option<(TermId, Option<ProofId>)>,
    plan: &'a HeadPlan,
    /// The position being filled, and how many of its columns are filled.
    open: Option<(HeadRun, usize)>,
    /// The premises the rule body matched, one per body fact.
    body_premises: Vec<ProofId>,
    substitution: IndexMap<String, TermId>,
    /// The proofs of the rows the head read before writing the row being
    /// proved, in order. Each is asked for with the proof of the term being
    /// interned, or with `None` for the row of a global. The supply runs dry
    /// inside the action that wrote the row.
    bridges: Box<dyn FnMut(&mut ProofBuilder, Option<ProofId>) -> Option<ProofId> + 'a>,
    walk: HeadWalk,
    /// Where the action being walked began.
    action_start: ActionStart,
    /// Whether the walk has asked for a bridge past the ones this row carries.
    dry: bool,
}

impl<'a> Firing<'a> {
    /// `walk` is a new walk or the one an earlier row of this firing left
    /// behind. `bridges` hands them over one at a time, starting where `walk`
    /// stopped taking.
    pub(crate) fn new(
        rule_name: &'a str,
        plan: &'a HeadPlan,
        walk: HeadWalk,
        body_premises: Vec<ProofId>,
        substitution: IndexMap<String, TermId>,
        bridges: Box<dyn FnMut(&mut ProofBuilder, Option<ProofId>) -> Option<ProofId> + 'a>,
    ) -> Self {
        Firing {
            rule_name,
            global_action: None,
            merge: None,
            result: None,
            plan,
            open: None,
            body_premises,
            substitution,
            bridges,
            walk,
            action_start: ActionStart::default(),
            dry: false,
        }
    }

    pub(crate) fn global(
        action: usize,
        plan: &'a HeadPlan,
        walk: HeadWalk,
        bridges: Box<dyn FnMut(&mut ProofBuilder, Option<ProofId>) -> Option<ProofId> + 'a>,
    ) -> Self {
        let mut firing = Self::new(
            "global action",
            plan,
            walk,
            Vec::new(),
            IndexMap::default(),
            bridges,
        );
        firing.global_action = Some(action);
        firing
    }

    pub(crate) fn merge(&mut self, function: String, old: ProofId, new: ProofId) {
        self.merge = Some((function, old, new));
    }

    /// The term the head's last expression evaluates to, and its connector
    /// when it holds a term the head built. `None` if the walk does not
    /// reach that expression.
    pub(crate) fn result(
        &mut self,
        proofs: &mut ProofBuilder,
    ) -> Option<(TermId, Option<ProofId>)> {
        self.fill(proofs);
        self.result
    }

    /// Give the walk the connector of each of `connectors`' variables, which
    /// the query bound.
    pub(crate) fn connectors(&mut self, connectors: HashMap<String, ProofId>) {
        self.walk.connectors.extend(connectors);
    }

    /// The walk to hand the next row of this firing. The action the supply ran
    /// dry in is put back, so the next row walks it with the bridge it wanted.
    pub(crate) fn into_walk(mut self) -> HeadWalk {
        if self.dry {
            self.walk.rewind(self.action_start);
        }
        self.walk
    }

    /// Every proof the head's lowering produces, by column. `None` at a column
    /// the walk numbers but the head produces no proof for.
    #[cfg(test)]
    pub(crate) fn proofs(&mut self, proofs: &mut ProofBuilder) -> &[Option<ProofId>] {
        self.fill(proofs);
        &self.walk.proofs
    }

    /// The proof the head's lowering produces at `column`.
    pub(crate) fn column(&mut self, proofs: &mut ProofBuilder, column: usize) -> ProofId {
        let rule_name = self.rule_name;
        self.fill(proofs);
        self.walk
            .proofs
            .get(column)
            .copied()
            .flatten()
            .unwrap_or_else(|| {
                panic!("rule {rule_name}'s head produces no proof at column {column}")
            })
    }

    /// Walk the head as far as this row's bridges reach: to the end of the action
    /// that asks for one past them, which is the action that wrote the row.
    fn fill(&mut self, proofs: &mut ProofBuilder) {
        let plan = self.plan;
        while !self.dry && self.walk.next_action < plan.actions.len() {
            self.action_start = self.walk.mark();
            let at = self.walk.next_action;
            self.walk.next_action += 1;
            match FlatAction::new(&plan.actions[at]) {
                FlatAction::Call {
                    var, call, head, ..
                } => {
                    let (term, connector) = if binds_globals(head) {
                        // The row proves the global's e-class equals the
                        // term the global is defined as, which is what the
                        // read stands for.
                        let Some(row) = self.take_bridge(proofs, None) else {
                            continue;
                        };
                        (proofs.store.get(row).rhs(), Some(proofs.sym(row)))
                    } else {
                        let connector = self.call(proofs, call);
                        (self.eval(proofs, call), connector)
                    };
                    match var {
                        Some(var) => self.bind(&var.name, term, connector),
                        None => self.result = Some((term, connector)),
                    }
                }
                FlatAction::Alias { var, value } => {
                    let term = self.eval(proofs, value);
                    self.bind(&var.name, term, self.connector(value));
                }
                FlatAction::Value(value) => {
                    let term = self.eval(proofs, value);
                    self.result = Some((term, self.connector(value)));
                }
                FlatAction::Union(lhs, rhs) => {
                    let lhs_connector = self.connector(lhs);
                    let rhs_connector = self.connector(rhs);
                    let lhs_term = self.eval(proofs, lhs);
                    let rhs_term = self.eval(proofs, rhs);
                    self.claim(HeadPosition::Union, |this| {
                        let own =
                            this.own(proofs, HeadProof::Own, Proposition::new(lhs_term, rhs_term));
                        match (lhs_connector, rhs_connector) {
                            // Nothing was built, so both endpoints' terms are the
                            // ones the head concluded over and the edge is that
                            // conclusion, in whichever direction the union-find
                            // asks for.
                            (None, None) => {
                                this.own(
                                    proofs,
                                    HeadProof::EdgeFromLhs,
                                    Proposition::new(lhs_term, rhs_term),
                                );
                                this.own(
                                    proofs,
                                    HeadProof::EdgeFromRhs,
                                    Proposition::new(rhs_term, lhs_term),
                                );
                            }
                            operands => this.union_edge(proofs, own, operands),
                        }
                    });
                }
                FlatAction::Into {
                    call, args, target, ..
                } => self.into(proofs, call, args, target),
                FlatAction::Set { head, value, .. } if binds_globals(head) => {
                    let term = self.eval(proofs, value);
                    let binding = match self.connector(value) {
                        Some(connector) => proofs.sym(connector),
                        None => proofs.fiat(term, term),
                    };
                    self.claim(HeadPosition::Bind, |this| {
                        this.push(HeadProof::Binding, Some(binding));
                    });
                }
                FlatAction::Set { head, args, value } => {
                    let mut steps = self.connectors_of(args);
                    if let Some(connector) = self.connector(value) {
                        steps.push((args.len(), connector));
                    }
                    let row = set_row_expr(head, args, value);
                    let row_term = self.eval(proofs, &row);
                    self.claim(HeadPosition::Set, |this| {
                        let own =
                            this.own(proofs, HeadProof::Own, Proposition::new(row_term, row_term));
                        let canonical = proofs.canonicalize(own, steps);
                        this.push(HeadProof::Canonical, Some(canonical));
                    });
                }
                FlatAction::Change { change, .. } => {
                    if matches!(change, Change::Subsume) {
                        self.claim(HeadPosition::Subsume, |_| ());
                    }
                }
                FlatAction::Panic => {}
            }
        }
    }

    /// Bind `var` to `term`, with its connector when it holds a term the
    /// head built.
    fn bind(&mut self, var: &str, term: TermId, connector: Option<ProofId>) {
        self.walk.bindings.insert(var.to_owned(), term);
        if let Some(connector) = connector {
            self.walk.connectors.insert(var.to_owned(), connector);
        }
    }

    /// The connector of `operand`, a variable or literal, when it holds a
    /// term the head built.
    fn connector(&self, operand: &ResolvedExpr) -> Option<ProofId> {
        match operand {
            ResolvedExpr::Var(_, var) => self.walk.connectors.get(&var.name).copied(),
            _ => None,
        }
    }

    /// The connector of each of `args` holding a term the head built, with
    /// the argument's position.
    fn connectors_of(&self, args: &[ResolvedExpr]) -> Vec<(usize, ProofId)> {
        let args = args.iter().enumerate();
        args.filter_map(|(index, arg)| Some((index, self.connector(arg)?)))
            .collect()
    }

    /// Walk `call`, a call of a constructor or a primitive, and answer with
    /// its connector when it holds a term the head built.
    fn call(&mut self, proofs: &mut ProofBuilder, call: &ResolvedExpr) -> Option<ProofId> {
        let ResolvedExpr::Call(_, head, args) = call else {
            unreachable!("a position holds a call")
        };
        let steps = self.connectors_of(args);
        let term = self.eval(proofs, call);
        // A primitive builds nothing itself.
        let builds = is_constructor(head);
        let position = if builds {
            HeadPosition::Built
        } else {
            HeadPosition::Call
        };
        self.claim(position, |this| {
            let own = this.own(proofs, HeadProof::Own, Proposition::new(term, term));
            if !builds {
                let result = proofs.primitive_result(own, steps);
                let proposition = proofs.store.get(result).proposition();
                return (proposition.lhs() != proposition.rhs()).then_some(result);
            }
            let to_canonical = proofs.canonicalize(own, steps);
            let canonical_reflexive = proofs.reflexive(to_canonical);
            this.push(HeadProof::Canonical, Some(canonical_reflexive));
            let connector = match this.bridge(proofs, to_canonical) {
                Some(bridge) => proofs.connect(to_canonical, bridge),
                None => to_canonical,
            };
            this.push(HeadProof::Connector, Some(connector));
            Some(connector)
        })
    }

    /// Walk a `union` that builds `call` into `target`'s e-class: its own
    /// conclusion stands in for an interning row, and the view row it writes
    /// states that e-class equals the term.
    fn into(
        &mut self,
        proofs: &mut ProofBuilder,
        call: &ResolvedExpr,
        args: &[ResolvedExpr],
        target: &ResolvedExpr,
    ) {
        let steps = self.connectors_of(args);
        let term = self.eval(proofs, call);
        let target_term = self.eval(proofs, target);
        let target_connector = self.connector(target);
        self.claim(HeadPosition::Into, |this| {
            let own = this.own(proofs, HeadProof::Own, Proposition::new(term, term));
            let to_canonical = proofs.canonicalize(own, steps);
            let edge = this.own(
                proofs,
                HeadProof::IntoEdge,
                Proposition::new(target_term, term),
            );
            let view = proofs.view_into(edge, to_canonical, target_connector);
            this.push(HeadProof::IntoView, Some(view));
        })
    }

    /// A `union`'s union-find edge, routed through the operands' written forms so
    /// both endpoints' proofs end at one shared term.
    fn union_edge(
        &mut self,
        proofs: &mut ProofBuilder,
        own: ProofId,
        operands: (Option<ProofId>, Option<ProofId>),
    ) {
        let (lhs, rhs) = operands;
        let (lhs_to, rhs_to) = proofs.union_to_shared(own, lhs, rhs);
        for (from, max_pf, min_pf) in [
            (HeadProof::EdgeFromLhs, lhs_to, rhs_to),
            (HeadProof::EdgeFromRhs, rhs_to, lhs_to),
        ] {
            let back = proofs.sym(min_pf);
            let edge = proofs.trans(max_pf, back);
            self.push(from, Some(edge));
        }
    }

    /// Fill the run of columns the layout gives this walk's next position, which
    /// must be a `position`.
    fn claim<R>(&mut self, position: HeadPosition, fill: impl FnOnce(&mut Self) -> R) -> R {
        let run = self.plan.layout.run(self.walk.next_position);
        assert_eq!(
            run.position, position,
            "rule {}'s walk is at a {position:?} where its layout has a {:?}",
            self.rule_name, run.position
        );
        assert_eq!(
            self.walk.proofs.len(),
            run.first,
            "rule {}'s walk reached the {:?} the layout puts at column {}, having filled {}",
            self.rule_name,
            position,
            run.first,
            self.walk.proofs.len()
        );
        self.walk.next_position += 1;
        let outer = self.open.replace((run, 0));
        assert!(outer.is_none(), "a head's positions do not nest");
        let out = fill(self);
        let (_, produced) = self.open.take().expect("the position stayed open");
        assert_eq!(
            produced,
            position.proofs().len(),
            "rule {}'s walk produced {produced} of a {position:?}'s {} proofs",
            self.rule_name,
            position.proofs().len()
        );
        out
    }

    /// Fill the open position's next column, which the layout says holds `proof`.
    fn push(&mut self, proof: HeadProof, id: Option<ProofId>) {
        let (run, produced) = self
            .open
            .as_mut()
            .expect("every proof the walk produces belongs to a position");
        assert_eq!(
            run.position.proofs().get(*produced),
            Some(&proof),
            "rule {}'s walk produced a {proof:?} where a {:?} holds {:?}",
            self.rule_name,
            run.position,
            run.position.proofs().get(*produced)
        );
        *produced += 1;
        self.walk.proofs.push(id);
    }

    /// The head's own conclusion, at the column holding `proof`.
    fn own(
        &mut self,
        proofs: &mut ProofBuilder,
        proof: HeadProof,
        proposition: Proposition,
    ) -> ProofId {
        if let Some((function, old, new)) = &self.merge {
            let id = proofs.push_shared_proof(
                SynthKey::Merge(function.clone(), *old, *new, self.walk.proofs.len()),
                Proof {
                    proposition,
                    justification: Justification::MergeFn {
                        function: function.clone(),
                        old_proof: *old,
                        new_proof: *new,
                    },
                },
            );
            self.push(proof, Some(id));
            return id;
        }
        if let Some(action) = self.global_action {
            let (run, _) = self.open.expect("a conclusion belongs to a position");
            // Which operand a union's conclusion states first.
            let union = match (run.position, proof) {
                (HeadPosition::Union, HeadProof::Own | HeadProof::EdgeFromLhs) => Some(false),
                (HeadPosition::Union, HeadProof::EdgeFromRhs) => Some(true),
                (HeadPosition::Into, HeadProof::IntoEdge) => {
                    let FlatAction::Into { target_is_lhs, .. } =
                        FlatAction::new(&self.plan.actions[run.action])
                    else {
                        unreachable!()
                    };
                    Some(!target_is_lhs)
                }
                _ => None,
            };
            let id = proofs.push_shared_proof(
                SynthKey::Action(action, self.walk.proofs.len(), union),
                Proof {
                    proposition,
                    justification: Justification::Fiat,
                },
            );
            self.push(proof, Some(id));
            return id;
        }
        let column = self.walk.proofs.len();
        let firing = *self
            .walk
            .firing
            .get_or_insert_with(|| proofs.rule_firing(self.rule_name, &self.body_premises));
        let id = proofs.push_shared_proof(
            SynthKey::Rule(firing, column),
            Proof {
                proposition,
                justification: Justification::Rule {
                    name: self.rule_name.to_string(),
                    premise_proofs: self.body_premises.clone(),
                    substitution: self.substitution.clone(),
                },
            },
        );
        self.push(proof, Some(id));
        id
    }

    /// The term `expr` evaluates to under the bindings in effect.
    fn eval(&mut self, proofs: &mut ProofBuilder, expr: &ResolvedExpr) -> TermId {
        eval_expr(
            self.rule_name,
            expr,
            &mut proofs.store.term_dag,
            &self.walk.bindings,
        )
        .unwrap_or_else(|err| panic!("rule {}'s head did not replay: {err}", self.rule_name))
    }

    /// The proof of the next row the head read, off the supply, asked for
    /// with `interned`. `None` once the supply has run dry, which ends the
    /// walk.
    fn take_bridge(
        &mut self,
        proofs: &mut ProofBuilder,
        interned: Option<ProofId>,
    ) -> Option<ProofId> {
        self.walk.bridges_taken += 1;
        let bridge = (self.bridges)(proofs, interned);
        self.dry = bridge.is_none();
        bridge
    }

    /// The next bridge off the supply: the view-row proof the head recorded for
    /// the term the walk just built, saying which e-class it interned into.
    ///
    /// `None` once the supply has run dry, which ends the walk.
    fn bridge(&mut self, proofs: &mut ProofBuilder, to_canonical: ProofId) -> Option<ProofId> {
        let taken = self.walk.bridges_taken;
        let bridge = self.take_bridge(proofs, Some(to_canonical))?;
        // Every proof this read can return ends at the canonical term. A
        // bridge that does not is one aligned to the wrong term, which would
        // otherwise compose into a proof of the wrong equality.
        assert_eq!(
            proofs.store.get(bridge).rhs(),
            proofs.store.get(to_canonical).rhs(),
            "rule {}'s bridge {taken} does not end at the canonical term",
            self.rule_name
        );
        Some(bridge)
    }
}

impl ProofBuilder {
    /// The proof that a term the head wrote equals the same term over its
    /// children's representatives: one `congr` per child the head built.
    pub(super) fn canonicalize(
        &mut self,
        own: ProofId,
        children: impl IntoIterator<Item = (usize, ProofId)>,
    ) -> ProofId {
        let mut to_canonical = own;
        for (child, step) in children {
            to_canonical = self.congr(to_canonical, child, step);
        }
        to_canonical
    }

    /// A built term's connector, from the term as written to the e-class the head
    /// interned it into: `dedup` states that e-class equals the canonical term, so
    /// the connector runs through the canonical term and back.
    pub(super) fn connect(&mut self, to_canonical: ProofId, dedup: ProofId) -> ProofId {
        let back = self.sym(dedup);
        self.trans(to_canonical, back)
    }

    /// Both operands of a `union` routed to one shared term, so the union-find
    /// edge can be composed in either orientation. `own` states the union's own
    /// conclusion `lhs = rhs`, and an operand's connector is present when the head
    /// built that operand; at least one of them must have been.
    pub(super) fn union_to_shared(
        &mut self,
        own: ProofId,
        lhs: Option<ProofId>,
        rhs: Option<ProofId>,
    ) -> (ProofId, ProofId) {
        match rhs {
            Some(rhs) => {
                let lhs_to = match lhs {
                    Some(lhs) => {
                        let back = self.sym(lhs);
                        self.trans(back, own)
                    }
                    None => own,
                };
                let rhs_to = self.sym(rhs);
                (lhs_to, rhs_to)
            }
            None => {
                let lhs = lhs.expect("one operand of the union was built");
                let lhs_to = self.sym(lhs);
                let rhs_to = self.sym(own);
                (lhs_to, rhs_to)
            }
        }
    }

    /// The view row a `union` that builds a term into `target`'s e-class
    /// writes: that e-class equals the term over its children's
    /// representatives. `edge` is the union's conclusion stated
    /// `target = term`, and `target` the target's own connector when the head
    /// built it too.
    pub(super) fn view_into(
        &mut self,
        edge: ProofId,
        to_canonical: ProofId,
        target: Option<ProofId>,
    ) -> ProofId {
        let to_dedup = self.trans(edge, to_canonical);
        match target {
            Some(target) => {
                let back = self.sym(target);
                self.trans(back, to_dedup)
            }
            None => to_dedup,
        }
    }
}
