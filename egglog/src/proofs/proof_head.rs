//! Replay a source head to recover its equality conclusions.
//!
//! [`HeadPlan`] shares action normalization with congruence lowering.
//! [`HeadLayout`] numbers the source conclusions and their connectors;
//! [`Firing`] reconstructs them from the source substitution and recorded reads.
//! Provenance recording does not use these proof columns.

use crate::congruence::head::{
    ActionPlan, ConstructInto, constructor_operand, visit_normalized_action,
};
use crate::{
    TermId,
    ast::{GenericAction, ResolvedAction, ResolvedExpr, Span},
    core::ResolvedCall,
    proofs::{
        congruence_lifting::{ProofBuilder, RuleFiringId, SynthKey},
        proof_checker::eval_expr,
        proof_format::{Justification, Proof, ProofId, Proposition},
    },
    util::{HashMap, HashSet, IndexMap},
};

/// One proof a head's walk produces, naming what a column holds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum HeadProof {
    /// The head's own conclusion about the term written here.
    Own,
    /// That conclusion restated over the children's representatives.
    Canonical,
    /// The term as written equals the e-class the head interned it into.
    Connector,
    /// A construct-into guest's dropped `union`, stated `target = guest`.
    DroppedEdge,
    /// A construct-into guest's view row: the target's e-class equals the guest's
    /// term over its children's representatives.
    GuestView,
    /// A `union`'s union-find edge — the `@UF` row's arrow from a term to its
    /// parent, proving `term = parent` — with the left operand as the term.
    /// Which operand that is comes out of the value ordering at run time, so the
    /// walk produces the edge both ways round.
    EdgeFromLhs,
    /// The same edge with the `union`'s right operand as the term.
    EdgeFromRhs,
}

/// A position a head's walk reaches, which claims one column per proof it
/// produces there.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum HeadPosition {
    /// A term the head builds.
    Built,
    /// A term built into another operand's e-class rather than a fresh one.
    Guest,
    /// Any other call: a primitive, a relation, a global lookup.
    Call,
    /// A `union`.
    Union,
    /// A `set`.
    Set,
}

impl HeadPosition {
    /// The proofs this position produces, in the order the walk produces them.
    pub(crate) fn proofs(self) -> &'static [HeadProof] {
        use HeadProof::*;
        match self {
            HeadPosition::Built => &[Own, Canonical, Connector],
            HeadPosition::Guest => &[Own, DroppedEdge, GuestView, Connector],
            HeadPosition::Call => &[Own],
            HeadPosition::Union => &[Own, EdgeFromLhs, EdgeFromRhs],
            HeadPosition::Set => &[Own, Canonical],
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
            HeadPosition::Guest => HeadProof::GuestView,
            HeadPosition::Union if swapped => HeadProof::EdgeFromRhs,
            HeadPosition::Union => HeadProof::EdgeFromLhs,
            HeadPosition::Call => panic!("a call writes no row"),
        };
        self.column(proof)
    }
}

/// The ordered proof conclusions of a normalized source head.
#[derive(Clone)]
pub(crate) struct HeadLayout {
    runs: Vec<HeadRun>,
}

impl HeadLayout {
    /// Lay the columns of a planned head out by walking it once.
    fn new(
        actions: &[ResolvedAction],
        construct_into: &HashMap<String, ConstructInto>,
        dropped: &HashSet<usize>,
    ) -> HeadLayout {
        let mut layout = HeadLayout { runs: vec![] };
        visit_head_positions::<false>(actions, construct_into, dropped, &mut |position, _, _| {
            layout.claim(position);
        });
        layout
    }

    /// The run of columns the walk's `position`th position claims.
    fn run(&self, position: usize) -> HeadRun {
        *self
            .runs
            .get(position)
            .unwrap_or_else(|| panic!("a head's walk has no position {position}"))
    }

    fn claim(&mut self, position: HeadPosition) {
        let first = self
            .runs
            .last()
            .map_or(0, |run| run.first + run.position.proofs().len());
        self.runs.push(HeadRun { position, first });
    }
}

fn visit_head_positions<const PATHS: bool>(
    actions: &[ResolvedAction],
    construct_into: &HashMap<String, ConstructInto>,
    dropped: &HashSet<usize>,
    visit: &mut impl FnMut(HeadPosition, usize, &[usize]),
) {
    fn expr<const PATHS: bool>(
        value: &ResolvedExpr,
        action: usize,
        path: &mut Vec<usize>,
        guest: bool,
        visit: &mut impl FnMut(HeadPosition, usize, &[usize]),
    ) {
        let ResolvedExpr::Call(_, _, args) = value else {
            return;
        };
        for (index, arg) in args.iter().enumerate() {
            if PATHS {
                path.push(index);
            }
            expr::<PATHS>(arg, action, path, false, visit);
            if PATHS {
                path.pop();
            }
        }
        let position = if guest {
            HeadPosition::Guest
        } else if constructor_operand(value).is_some() {
            HeadPosition::Built
        } else {
            HeadPosition::Call
        };
        visit(position, action, path);
    }
    for (at, action) in actions.iter().enumerate() {
        if dropped.contains(&at) {
            continue;
        }
        match action {
            ResolvedAction::Let(_, var, value) => {
                expr::<PATHS>(
                    value,
                    at,
                    &mut if PATHS { vec![0] } else { vec![] },
                    construct_into.contains_key(&var.name),
                    visit,
                );
            }
            ResolvedAction::Expr(_, value) => expr::<PATHS>(
                value,
                at,
                &mut if PATHS { vec![0] } else { vec![] },
                false,
                visit,
            ),
            ResolvedAction::Union(_, lhs, rhs) => {
                expr::<PATHS>(
                    lhs,
                    at,
                    &mut if PATHS { vec![0] } else { vec![] },
                    false,
                    visit,
                );
                expr::<PATHS>(
                    rhs,
                    at,
                    &mut if PATHS { vec![1] } else { vec![] },
                    false,
                    visit,
                );
                visit(HeadPosition::Union, at, &[]);
            }
            ResolvedAction::Set(_, _, args, value) => {
                for (index, arg) in args.iter().enumerate() {
                    expr::<PATHS>(
                        arg,
                        at,
                        &mut if PATHS { vec![index] } else { vec![] },
                        false,
                        visit,
                    );
                }
                expr::<PATHS>(
                    value,
                    at,
                    &mut if PATHS { vec![args.len()] } else { vec![] },
                    false,
                    visit,
                );
                visit(HeadPosition::Set, at, &[]);
            }
            ResolvedAction::Change(..) | ResolvedAction::Panic(..) => {}
        }
    }
}

/// A lowered action block and the layout used to reconstruct its proofs.
pub(crate) struct HeadPlan {
    pub lowering: ActionPlan,
    pub layout: HeadLayout,
}

impl HeadPlan {
    pub(crate) fn new(actions: &[ResolvedAction], fresh: &mut dyn FnMut() -> String) -> Self {
        let lowering = ActionPlan::new(actions, fresh);
        let layout = HeadLayout::new(
            &lowering.actions,
            &lowering.construct_into,
            &lowering.dropped,
        );
        HeadPlan { lowering, layout }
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

    pub(crate) fn source_position(
        &self,
        column: usize,
        original: &[ResolvedAction],
    ) -> (usize, Vec<usize>) {
        let mut next = 0;
        let mut selected = None;
        visit_head_positions::<true>(
            &self.lowering.actions,
            &self.lowering.construct_into,
            &self.lowering.dropped,
            &mut |position, action, path| {
                let end = next + position.proofs().len();
                if (next..end).contains(&column) {
                    selected = Some((action, path.to_vec()));
                }
                next = end;
            },
        );
        let (normalized, mut path) = selected.expect("the head column was evaluated");
        let mut next = 0;
        let mut selected = None;
        for (at, action) in original.iter().enumerate() {
            visit_normalized_action(action, &mut || "@origin".into(), &mut |operand, _| {
                if next == normalized {
                    if let Some(operand) = operand {
                        path[0] = operand;
                    }
                    selected = Some(at);
                }
                next += 1;
            });
        }
        (selected.expect("the normalized head action exists"), path)
    }
}

/// The row a `set` writes, as a call the head can evaluate: a custom function
/// stores its output as the last argument.
fn set_row_expr(
    span: &Span,
    func: &ResolvedCall,
    args: &[ResolvedExpr],
    value: &ResolvedExpr,
) -> ResolvedExpr {
    let mut row = args.to_vec();
    row.push(value.clone());
    ResolvedExpr::Call(span.clone(), func.clone(), row)
}

/// How far a rule head's walk has got, and everything it produced on the way.
///
/// Each rule proof of a firing walks the head only as far as its own bridges
/// reach, and hands what it produced to the next one, which carries on from
/// there. What it holds is what the whole walk would have produced this far.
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
    /// What the head's variables stand for, as the walk binds them. Empty until
    /// the first walk, which seeds it with the globals and the substitution.
    bindings: HashMap<String, TermId>,
    /// A variable holding a term the head built -> that term's connector.
    connectors: HashMap<String, ProofId>,
}

impl HeadWalk {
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

/// One firing of a rule head, and the flat array of proofs its lowering produces.
///
/// Each position of the walk fills the run of columns [`HeadLayout`] gives it,
/// in the order [`HeadPosition::proofs`] lists them. The array lives in a
/// [`HeadWalk`], which one rule proof of the firing hands on to the next.
pub(crate) struct Firing<'a> {
    rule_name: &'a str,
    global_action: Option<usize>,
    merge: Option<(String, ProofId, ProofId)>,
    result: Option<ProofId>,
    plan: &'a HeadPlan,
    /// The position being filled, and how many of its columns are filled.
    open: Option<(HeadRun, usize)>,
    /// The premises the rule body matched, one per body fact.
    body_premises: Vec<ProofId>,
    substitution: IndexMap<String, TermId>,
    /// The bridges the requesting rule proof row carries, in the order the head
    /// interned them, each asked for with the proof of the term being interned.
    /// The supply runs dry inside the action the row was minted in.
    bridges: Box<dyn FnMut(&mut ProofBuilder<'_>, ProofId) -> Option<ProofId> + 'a>,
    walk: HeadWalk,
    /// Where the action being walked began.
    action_start: ActionStart,
    /// Whether the walk has asked for a bridge past the ones this row carries.
    dry: bool,
}

impl<'a> Firing<'a> {
    /// `bindings` must resolve every variable the head reads — the globals plus
    /// the body's substitution — unless a walk is handed to [`Self::carry_on`],
    /// which brings its own. `bridges` hands them over one at a time, starting
    /// where that walk stopped taking.
    pub(crate) fn new(
        rule_name: &'a str,
        plan: &'a HeadPlan,
        bindings: HashMap<String, TermId>,
        body_premises: Vec<ProofId>,
        substitution: IndexMap<String, TermId>,
        bridges: Box<dyn FnMut(&mut ProofBuilder<'_>, ProofId) -> Option<ProofId> + 'a>,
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
            walk: HeadWalk {
                bindings,
                ..HeadWalk::default()
            },
            action_start: ActionStart::default(),
            dry: false,
        }
    }

    pub(crate) fn global(
        action: usize,
        plan: &'a HeadPlan,
        bindings: HashMap<String, TermId>,
        bridges: Box<dyn FnMut(&mut ProofBuilder<'_>, ProofId) -> Option<ProofId> + 'a>,
    ) -> Self {
        let mut firing = Self::new(
            "global action",
            plan,
            bindings,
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

    pub(crate) fn result(&mut self, store: &mut ProofBuilder<'_>) -> Option<ProofId> {
        self.fill(store);
        self.result
    }

    pub(crate) fn connectors(&mut self, connectors: HashMap<String, ProofId>) {
        self.walk.connectors.extend(connectors);
    }

    pub(crate) fn binding(&mut self, store: &mut ProofBuilder<'_>) -> ProofId {
        self.fill(store);
        let GenericAction::Let(_, var, _) = &self.plan.lowering.actions[0] else {
            panic!("a global binding comes from a let action");
        };
        if let Some(&connector) = self.walk.connectors.get(&var.name) {
            return sym(store, connector);
        }
        let term = self.walk.bindings[&var.name];
        store.fiat(term, term)
    }

    /// Carry on from `walk`, which an earlier row of this firing left behind.
    pub(crate) fn carry_on(&mut self, walk: HeadWalk) {
        self.walk = walk;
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
    pub(crate) fn proofs(&mut self, store: &mut ProofBuilder<'_>) -> &[Option<ProofId>] {
        self.fill(store);
        &self.walk.proofs
    }

    /// The proof the head's lowering produces at `column`.
    pub(crate) fn column(&mut self, store: &mut ProofBuilder<'_>, column: usize) -> ProofId {
        let rule_name = self.rule_name;
        self.fill(store);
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
    /// that asks for one past them, which is the action the row was minted in.
    fn fill(&mut self, store: &mut ProofBuilder<'_>) {
        let plan = self.plan;
        while !self.dry && self.walk.next_action < plan.lowering.actions.len() {
            self.action_start = self.walk.mark();
            let at = self.walk.next_action;
            self.walk.next_action += 1;
            if plan.lowering.dropped.contains(&at) {
                continue;
            }
            match &plan.lowering.actions[at] {
                GenericAction::Let(_, var, expr) => {
                    let connector = match self.plan.lowering.construct_into.get(&var.name) {
                        Some(into) => self.guest(store, expr, &into.target),
                        None => self.expr(store, expr),
                    };
                    let term = self.eval(store, expr);
                    self.walk.bindings.insert(var.name.clone(), term);
                    if let Some(connector) = connector {
                        self.walk.connectors.insert(var.name.clone(), connector);
                    }
                }
                GenericAction::Expr(_, expr) => {
                    self.result = self.expr(store, expr);
                }
                GenericAction::Union(_, lhs, rhs) => {
                    let lhs_connector = self.expr(store, lhs);
                    let rhs_connector = self.expr(store, rhs);
                    let lhs_term = self.eval(store, lhs);
                    let rhs_term = self.eval(store, rhs);
                    self.claim(HeadPosition::Union, |this| {
                        let own =
                            this.own(store, HeadProof::Own, Proposition::new(lhs_term, rhs_term));
                        match (lhs_connector, rhs_connector) {
                            // Nothing was built, so both endpoints' terms are the
                            // ones the head concluded over and the edge is that
                            // conclusion, in whichever direction the union-find
                            // asks for.
                            (None, None) => {
                                this.own(
                                    store,
                                    HeadProof::EdgeFromLhs,
                                    Proposition::new(lhs_term, rhs_term),
                                );
                                this.own(
                                    store,
                                    HeadProof::EdgeFromRhs,
                                    Proposition::new(rhs_term, lhs_term),
                                );
                            }
                            operands => this.union_edge(store, own, operands),
                        }
                    });
                }
                GenericAction::Set(span, func, args, value) => {
                    let mut steps = self.args(store, args);
                    if let Some(connector) = self.expr(store, value) {
                        steps.push((args.len(), connector));
                    }
                    let row = set_row_expr(span, func, args, value);
                    let row_term = self.eval(store, &row);
                    self.claim(HeadPosition::Set, |this| {
                        let own =
                            this.own(store, HeadProof::Own, Proposition::new(row_term, row_term));
                        let canonical = store.canonicalize(own, steps);
                        this.push(HeadProof::Canonical, Some(canonical));
                    });
                }
                GenericAction::Change(..) | GenericAction::Panic(..) => {}
            }
        }
    }

    /// Walk `expr`, and answer with its connector when it holds a term the head
    /// built.
    fn expr(&mut self, store: &mut ProofBuilder<'_>, expr: &ResolvedExpr) -> Option<ProofId> {
        let ResolvedExpr::Call(_, _, args) = expr else {
            // A variable's value comes from wherever it was bound; a literal
            // holds no built term.
            return match expr {
                ResolvedExpr::Var(_, var) => self.walk.connectors.get(&var.name).copied(),
                _ => None,
            };
        };
        let steps = self.args(store, args);
        let term = self.eval(store, expr);
        // A primitive or a global lookup builds nothing itself, though a
        // constructor argument of it is still built.
        let builds = constructor_operand(expr).is_some();
        let position = if builds {
            HeadPosition::Built
        } else {
            HeadPosition::Call
        };
        self.claim(position, |this| {
            let own = this.own(store, HeadProof::Own, Proposition::new(term, term));
            if !builds {
                let result = store.primitive_result(own, steps);
                let proposition = store.store.get(result).proposition();
                return (proposition.lhs() != proposition.rhs()).then_some(result);
            }
            let to_canonical = store.canonicalize(own, steps);
            let canonical_reflexive = store.reflexive(to_canonical);
            this.push(HeadProof::Canonical, Some(canonical_reflexive));
            let connector = match this.bridge(store, to_canonical) {
                Some(bridge) => store.connect(to_canonical, bridge),
                None => to_canonical,
            };
            this.push(HeadProof::Connector, Some(connector));
            Some(connector)
        })
    }

    /// Walk a construct-into guest, whose constructor is built into `target`'s
    /// e-class: the dropped `union`'s edge stands in for the interning row, and
    /// the guest's view row states that e-class equals the guest's term.
    fn guest(
        &mut self,
        store: &mut ProofBuilder<'_>,
        expr: &ResolvedExpr,
        target: &str,
    ) -> Option<ProofId> {
        let (_, args) =
            constructor_operand(expr).expect("a construct-into guest is a constructor application");
        let steps = self.args(store, args);
        let term = self.eval(store, expr);
        self.claim(HeadPosition::Guest, |this| {
            let own = this.own(store, HeadProof::Own, Proposition::new(term, term));
            let to_canonical = store.canonicalize(own, steps);
            let target_term = *this.walk.bindings.get(target).unwrap_or_else(|| {
                panic!(
                    "rule {}'s construct-into target {target} is unbound",
                    this.rule_name
                )
            });
            let edge = this.own(
                store,
                HeadProof::DroppedEdge,
                Proposition::new(target_term, term),
            );
            let target_connector = this.walk.connectors.get(target).copied();
            let view = store.guest_view(edge, to_canonical, target_connector);
            this.push(HeadProof::GuestView, Some(view));
            let connector = store.connect(to_canonical, view);
            this.push(HeadProof::Connector, Some(connector));
            Some(connector)
        })
    }

    /// Walk a call's arguments, keeping the connector of each one holding a term
    /// the head built, at the position it sits in the call.
    fn args(
        &mut self,
        store: &mut ProofBuilder<'_>,
        args: &[ResolvedExpr],
    ) -> Vec<(usize, ProofId)> {
        let mut steps = vec![];
        for (index, arg) in args.iter().enumerate() {
            if let Some(connector) = self.expr(store, arg) {
                steps.push((index, connector));
            }
        }
        steps
    }

    /// A `union`'s union-find edge, routed through the operands' written forms so
    /// both endpoints' proofs end at one shared term.
    fn union_edge(
        &mut self,
        store: &mut ProofBuilder<'_>,
        own: ProofId,
        operands: (Option<ProofId>, Option<ProofId>),
    ) {
        let (lhs, rhs) = operands;
        let (lhs_to, rhs_to) = store.union_to_shared(own, lhs, rhs);
        for (from, max_pf, min_pf) in [
            (HeadProof::EdgeFromLhs, lhs_to, rhs_to),
            (HeadProof::EdgeFromRhs, rhs_to, lhs_to),
        ] {
            let back = sym(store, min_pf);
            let edge = trans(store, max_pf, back);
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
        store: &mut ProofBuilder<'_>,
        proof: HeadProof,
        proposition: Proposition,
    ) -> ProofId {
        if let Some((function, old, new)) = &self.merge {
            let id = store.push_shared_proof(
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
            let current = &self.plan.lowering.actions[self.walk.next_action - 1];
            let union = match proof {
                HeadProof::DroppedEdge => {
                    let GenericAction::Let(_, var, _) = current else {
                        unreachable!()
                    };
                    Some(!self.plan.lowering.construct_into[&var.name].target_is_lhs)
                }
                HeadProof::EdgeFromLhs => Some(false),
                HeadProof::EdgeFromRhs => Some(true),
                HeadProof::Own if matches!(current, GenericAction::Union(..)) => Some(false),
                _ => None,
            };
            let id = store.push_shared_proof(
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
            .get_or_insert_with(|| store.rule_firing(self.rule_name, &self.body_premises));
        let id = store.push_shared_proof(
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
    fn eval(&mut self, store: &mut ProofBuilder<'_>, expr: &ResolvedExpr) -> TermId {
        eval_expr(
            self.rule_name,
            expr,
            &mut store.store.term_dag,
            &self.walk.bindings,
        )
        .unwrap_or_else(|err| panic!("rule {}'s head did not replay: {err}", self.rule_name))
    }

    /// The next bridge off the supply: the view-row proof the head recorded for
    /// the term the walk just built, saying which e-class it interned into.
    ///
    /// `None` once the supply has run dry, which ends the walk.
    fn bridge(&mut self, store: &mut ProofBuilder<'_>, to_canonical: ProofId) -> Option<ProofId> {
        let taken = self.walk.bridges_taken;
        self.walk.bridges_taken += 1;
        let Some(bridge) = (self.bridges)(store, to_canonical) else {
            self.dry = true;
            return None;
        };
        // Every proof this read can return — an existing row's, a rebuilt row's, a
        // construct-into guest view, or a retained canonical view — ends at
        // the canonical term. A bridge that does not is one aligned to the wrong
        // term, which would otherwise compose into a proof of the wrong equality.
        assert_eq!(
            store.store.get(bridge).rhs(),
            store.store.get(to_canonical).rhs(),
            "rule {}'s bridge {taken} does not end at the canonical term",
            self.rule_name
        );
        Some(bridge)
    }
}

impl ProofBuilder<'_> {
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

    /// `t = t` for the term `to_canonical` reaches.
    pub(super) fn reflexive(&mut self, to_canonical: ProofId) -> ProofId {
        let back = self.sym(to_canonical);
        self.trans(back, to_canonical)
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

    /// A construct-into guest's view-row proof: the target's e-class equals the
    /// guest's term over its children's representatives. `edge` is the dropped
    /// `union`'s equality stated `target = guest`, and `target` the target's own
    /// connector when the head built it too.
    pub(super) fn guest_view(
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

    pub(super) fn sym(&mut self, proof: ProofId) -> ProofId {
        sym(self, proof)
    }

    pub(super) fn trans(&mut self, left: ProofId, right: ProofId) -> ProofId {
        trans(self, left, right)
    }

    pub(super) fn congr(&mut self, base: ProofId, child: usize, step: ProofId) -> ProofId {
        congr(self, base, child, step)
    }
}

/// Reverse an equality, sharing the result with other uses of its proof.
pub(super) fn sym(store: &mut ProofBuilder<'_>, proof: ProofId) -> ProofId {
    let prop = store.store.get(proof).proposition().clone();
    store.push_shared_proof(
        SynthKey::Sym(proof),
        Proof {
            proposition: Proposition::new(prop.rhs, prop.lhs),
            justification: Justification::Sym(proof),
        },
    )
}

/// `Trans(left, right)`. Panics unless the two meet at the same middle term.
pub(super) fn trans(store: &mut ProofBuilder<'_>, left: ProofId, right: ProofId) -> ProofId {
    let lhs = store.store.get(left).lhs();
    let rhs = store.store.get(right).rhs();
    assert_eq!(
        store.store.get(left).rhs(),
        store.store.get(right).lhs(),
        "transitivity requires matching middle terms"
    );
    store.push_shared_proof(
        SynthKey::Trans(left, right),
        Proof {
            proposition: Proposition::new(lhs, rhs),
            justification: Justification::Trans(left, right),
        },
    )
}

/// `Congr(base, child_index, child_proof)`: `base`'s right-hand side with the
/// child at `child_index` rewritten by `child_proof`. Panics unless
/// `child_proof` starts at that child.
pub(super) fn congr(
    store: &mut ProofBuilder<'_>,
    base: ProofId,
    child_index: usize,
    child_proof: ProofId,
) -> ProofId {
    let lhs = store.store.get(base).lhs();
    let base_rhs = store.store.get(base).rhs();
    let child_rhs = store.store.get(child_proof).rhs();
    store
        .store
        .assert_congr_starts_at_child(base_rhs, child_index, child_proof);
    let rhs = store
        .store
        .replace_term_child(base_rhs, child_index, child_rhs);
    store.push_shared_proof(
        SynthKey::Congr(base, child_index, child_proof),
        Proof {
            proposition: Proposition::new(lhs, rhs),
            justification: Justification::Congr {
                proof: base,
                child_index,
                child_proof,
            },
        },
    )
}
