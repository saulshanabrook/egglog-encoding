//! Recorded and source proof representations, storage, and printing.

use crate::{
    Term, TermDag, TermId,
    ast::ResolvedNCommand,
    typechecking::PrimitiveValidator,
    util::{HashMap, HashSet, IndexMap, IndexSet, SymbolGen},
};

use egglog_ast::generic_ast::Literal;
use egglog_numeric_id::{DenseIdMap, NumericId, define_id};
use std::{
    fmt,
    hash::{Hash, Hasher},
};

define_id!(
    pub(super) RawProofId,
    u32,
    "An identifier for a proof in a RawProofStore"
);
define_id!(pub ProofId, u32, "An identifier for a proof in a ProofStore");

impl fmt::Display for ProofId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.index())
    }
}

/// Print a proof S-expression with let bindings for shared subproofs and terms.
pub fn proof_term_to_string(dag: &TermDag, proof: TermId) -> String {
    let mut symbols = SymbolGen::new(String::new());
    let mut buffer = String::new();
    let root = dag.to_string_with_let_internal(&mut symbols, proof, &mut buffer, |head| {
        match head {
            "=" => "prop",
            "Fiat" | "Rule" | "Merge" | "Trans" | "Sym" | "Congr" | "Proj"
            | "ContainerNormalize" | "Eval" | "Equivariance" | "Alpha" | "RenamingEq" => "prf",
            _ => "t",
        }
        .to_string()
    });
    buffer.push_str(&root);
    buffer
}

/// Proofs about the lowered program's rows, assembled before lifting.
#[derive(Default)]
pub(super) struct RawProofStore {
    pub(super) term_dag: TermDag,
    /// The proofs added so far, hash-consed: a [`RawProofId`] is an index into
    /// it, and equal ids mean equal trees.
    store: IndexSet<RawProof>,
}

impl RawProofStore {
    pub(super) fn get(&self, proof: RawProofId) -> &RawProof {
        &self.store[proof.index()]
    }

    /// Stored raw operations, including Eval side conditions.
    pub(super) fn proofs(&self) -> impl Iterator<Item = (RawProofId, &RawProof)> {
        self.store
            .iter()
            .enumerate()
            .map(|(i, proof)| (RawProofId::from_usize(i), proof))
    }
}

/// Recorded evidence that can be lifted against the command history of the
/// same e-graph. Later commands do not change its checking context.
pub struct RecordedProofs {
    pub(super) program_len: usize,
    pub(super) raw: RawProofStore,
    pub(super) roots: Vec<RawProofId>,
    pub(super) normalizers: HashMap<String, PrimitiveValidator>,
    pub(super) value_heads: HashSet<String>,
}

impl fmt::Debug for RecordedProofs {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RecordedProofs")
            .field("roots", &self.roots)
            .field("steps", &self.raw.store.len())
            .finish_non_exhaustive()
    }
}

impl RecordedProofs {
    /// The checking-program prefix against which these inputs were recorded.
    pub fn checking_program<'a>(&self, graph: &'a crate::EGraph) -> &'a [ResolvedNCommand] {
        &graph.proof_check_program[..self.program_len]
    }
}

/// The rows a head's actions looked up, which replaying the head needs.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub(super) struct HeadEvidence {
    /// The view row each interned term found, in the order the head builds
    /// the terms.
    pub bridges: Vec<RawProofId>,
    /// The row binding each global the head reads, by the global's name.
    pub globals: Vec<(String, RawProofId)>,
}

/// Which conclusion of a top-level action a proof is.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(super) enum HeadConclusion {
    /// A column of the action's replay; see [`crate::proofs::proof_head`].
    Column(usize),
    /// The value the action binds a global to.
    Binding,
}

/// Justifies a single grounded equality t1 = t2.
/// Compared to [`Proof`], a [`RawProof`] leaves out the implicit [`Proposition`] being proven (in some cases) and
/// leaves off the implicit rule substitution.
/// Lifting to a [`Proof`] with [`ProofStore::lift`] fills in these details.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(super) enum RawProof {
    /// Equalities added at the top level are justified by fiat.
    Fiat(TermId, TermId),
    /// Given a rule name and proofs for each premise, produces a proof of a
    /// grounded equality from the head of the rule. The substitution is implicit —
    /// in [`Justification::Rule`] it is explicit.
    ///
    /// The second list holds one *bridge* premise per subterm the head interned —
    /// the view-row proof that says which e-class it landed in — in construction
    /// order. The column names which proof of the head's lowering this is (see
    /// [`crate::proofs::proof_head`]); lifting derives the equality from that
    /// and the bridges, so the row stores no terms.
    Rule(String, Vec<RawProofId>, HeadEvidence, i64),
    /// A top-level action's conclusion and the view rows its constructors read.
    Action(usize, HeadEvidence, HeadConclusion),
    /// A lowered merge effect; no column denotes the function's resulting row.
    MergeHead(String, RawProofId, RawProofId, HeadEvidence, Option<usize>),
    Trans(RawProofId, RawProofId),
    Sym(RawProofId),
    /// given a proof that t1 = f(..., ci, ...)
    /// and the child index i of ci in the term f(..., ci, ...)
    /// and a proof that ci = c2,
    /// produces a justification that t1 = f(..., c2, ...)
    Congr(RawProofId, usize, RawProofId),
    /// Given a proof that `t1 = c` and a child proof `a = b`, produces a
    /// justification that `t1 = c'` where every child of `c` equal to `a` is
    /// replaced by `b`. Minted by container rebuilds, which see elements in
    /// value order rather than the term form's canonical child order.
    /// Desugared by [`ProofStore::lift`] into positional
    /// [`Justification::Congr`] steps computed against the actual term.
    CongrAll(RawProofId, RawProofId),
    /// given a proof that t1 = f(..., ci, ...) and the child index i,
    /// produces a justification that ci = ci.
    Proj(RawProofId, usize),
    /// A rule body read an element out of a container with a primitive: the
    /// rule, the call's index in that rule's body, and a proof per argument.
    /// Justifies that the element equals itself.
    ///
    /// The call is named by where it sits rather than by the primitive's name,
    /// which would not pin down a validator since primitives are overloaded.
    /// [`ProofStore::lift`] runs that validator on the argument terms and
    /// desugars this into one or more [`RawProof::Proj`] steps along the path to
    /// the result.
    ProjPrim(String, usize, Vec<RawProofId>),
    /// A scalar value computed from body bindings, including container side conditions.
    BodyValue(String, usize, Vec<(String, RawProofId)>),
    /// Given a proof that `t1 = c` for a container term `c`, produces a proof of
    /// `t1 = normalize(c)` — the container's canonicalization (reorder/dedup/
    /// merge), which a structural `Congr` chain can't express.
    ContainerNormalize(RawProofId),
    /// Marks the proof of a container side condition (a container-producing
    /// primitive applied in a rule body). It carries nothing: the side condition
    /// is re-evaluated against the rule body when checked (see
    /// `check_side_condition`), so the proof needs no term.
    Eval,
}

/// A [`ProofStore`] is similar to a [`TermDag`].
/// It's a hash-consed arena enabling proofs to share sub-proofs.
/// We refer to proofs with a [`ProofId`] which is an index into the store, used with [`ProofStore::get`] to retrieve the proof.
#[derive(Clone)]
pub struct ProofStore {
    pub(super) term_dag: TermDag,
    pub(super) id_to_proof: DenseIdMap<ProofId, Proof>,
    /// Container constructor head -> its validator (the container's term
    /// normalizer), used by [`ProofStore::normalize_container`].
    pub(super) container_normalizers: HashMap<String, PrimitiveValidator>,
    /// Canonical value-term heads for base sorts whose values termify as
    /// applications (see `Sort::prim_value_constructor`). A term built from one of
    /// these heads over literals is a self-evident value, so the checker accepts a
    /// reflexive `Fiat` over it ([`ProofStore::reflexive_value_term`]).
    pub(super) prim_value_constructors: HashSet<String>,
}

impl fmt::Debug for ProofStore {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // `container_normalizers` holds closures (not `Debug`); show its heads.
        f.debug_struct("ProofStore")
            .field("term_dag", &self.term_dag)
            .field("id_to_proof", &self.id_to_proof)
            .field(
                "container_normalizers",
                &self.container_normalizers.keys().collect::<Vec<_>>(),
            )
            .finish()
    }
}

/// In egglog, all proofs prove a [`Proposition`], which is an equality between two terms.
/// An egglog e-graph is a partial equality relation, closed under symmetry, transitivity, and congruence.
///
/// Note that egglog does not assume reflexivity! For a term t, it's not assumed that t = t.
/// Once an egglog action adds a term, for example (Add 1 2), then the equality (Add 1 2) = (Add 1 2) can be proven.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Proposition {
    pub lhs: TermId,
    pub rhs: TermId,
}

impl Proposition {
    /// Create a new proposition representing the equality lhs = rhs.
    pub fn new(lhs: TermId, rhs: TermId) -> Self {
        Proposition { lhs, rhs }
    }

    /// Get the left-hand side of the equality
    pub fn lhs(&self) -> TermId {
        self.lhs
    }

    /// Get the right-hand side of the equality
    pub fn rhs(&self) -> TermId {
        self.rhs
    }
}

/// A proof shows that a [`Proposition`] is true, justified by a [`Justification`].
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Proof {
    pub(super) proposition: Proposition,
    pub(super) justification: Justification,
}

/// Justifies a [`Proposition`] using one of several proof rules.
/// Some justifications are axioms of egglog, like Sym, Trans, and Congr.
/// Other justifications are based on user input, like Fiat, Rule, and MergeFn.
///
/// Compared to the crate-internal `RawProof`, a [`Justification`] is always paired with the
/// [`Proposition`] being proven (in a [`Proof`]).
/// Additionally, [`Justification::Rule`] includes the explicit substitution mapping variable names to terms,
/// while `RawProof::Rule` leaves this implicit.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Justification {
    /// Equalities added at the top level are justified by fiat.
    /// Primitive reflexive equalities like 2 = 2 are also justified by Fiat.
    /// Reflexivity of equality is not assumed: a proof of `t = t`` must correspond to some `t` added at the top level.
    Fiat,
    /// Proves a grounded equality `t1 = t2` which appears
    /// in the body of a rule given a substitution given proofs
    /// for each premise ([`Fact`](crate::ast::Fact)) of the rule.
    /// If the [`Proposition`] proven is a term like `t = t`,
    /// t may be a subexpression of the body of the rule under the substitution.
    ///
    /// A proof for a premise is an equality t1 = t2 that matches the premise under some substitution.
    /// A proof for a premise that doesn't involve equality (i.e. (Add a b)) gives a proof of t1 = t2 where t2 matches the premise.
    /// A proof for a premise about a funciton (= (f a b ...) c) gives a proof (f a b ... c) = (f a b ... c).
    Rule {
        name: String,
        premise_proofs: Vec<ProofId>,
        /// Ordered by where each variable first occurs in the rule body.
        substitution: IndexMap<String, TermId>,
    },
    /// Given two proofs f(c1, c2, ..., old) = f(c1, c2, ..., old) and f(c1, c2, ..., new) = f(c1, c2, ..., new),
    /// proves either:
    /// 1. f(c1, c2, ..., merge_fn) = f(c1, c2, ..., merge_fn) where merge_fn is the merge function of function f applied to old and new, or
    /// 2. t = t where t is a subexpression of the merge function applied to old and new.
    MergeFn {
        function: String,
        old_proof: ProofId,
        new_proof: ProofId,
    },
    /// Given proofs of t1 = t2 and t2 = t3, produces a proof of t1 = t3.
    /// An axiom egglog assumes.
    Trans(ProofId, ProofId),
    /// Given a proof of t1 = t2, produces a proof of t2 = t1.
    /// An axiom egglog assumes.
    Sym(ProofId),
    /// Extends an equality proof with a congruence step.
    /// Given
    /// 1) a `proof` with proposition `t1 = f(..., ci, ...)`
    /// 2) and the `child_index` of `ci` in the term `f(..., ci, ...)`
    /// 3) and a child_proof with proposition ci = c2,
    ///
    /// proves `t1 = f(..., c2, ...)`.
    ///
    /// An axiom egglog assumes.
    Congr {
        proof: ProofId,
        child_index: usize,
        child_proof: ProofId,
    },
    /// Projects a subterm out of an equality already proven.
    /// Given
    /// 1) a `proof` with proposition `t1 = f(..., ci, ...)`
    /// 2) and the `child_index` of `ci` in the term `f(..., ci, ...)`,
    ///
    /// proves `ci = ci`.
    ///
    /// An axiom egglog assumes: a term only enters a provable equality once it
    /// has been built, and building it built its children.
    Proj { proof: ProofId, child_index: usize },
    /// Given a `proof` of `t1 = c` for a container term `c`, proves
    /// `t1 = normalize(c)` — the container's canonicalization (sort by
    /// [`TermDag::ast_cmp`]; dedup for sets; last-write-wins for maps). Sound by
    /// the assumption that normalization preserves the container's value; the
    /// checker recomputes it.
    ContainerNormalize { proof: ProofId },
    /// Marks the proof of a container side condition. It proves nothing on its
    /// own; the side condition is re-evaluated against the rule body when the
    /// rule is checked (see `check_side_condition`), which is what establishes
    /// the container's value. The `Proof`'s proposition is a placeholder.
    Eval,
}

impl Justification {
    /// Immediate proof dependencies, in the order used by this step.
    pub fn premises(&self) -> Vec<ProofId> {
        match self {
            Self::Fiat | Self::Eval => vec![],
            Self::Rule { premise_proofs, .. } => premise_proofs.clone(),
            Self::MergeFn {
                old_proof,
                new_proof,
                ..
            } => vec![*old_proof, *new_proof],
            Self::Trans(left, right) => vec![*left, *right],
            Self::Sym(proof) | Self::Proj { proof, .. } | Self::ContainerNormalize { proof } => {
                vec![*proof]
            }
            Self::Congr {
                proof, child_proof, ..
            } => vec![*proof, *child_proof],
        }
    }
}

impl Hash for Justification {
    fn hash<H: Hasher>(&self, state: &mut H) {
        std::mem::discriminant(self).hash(state);
        self.premises().hash(state);
        match self {
            Self::Rule {
                name, substitution, ..
            } => {
                name.hash(state);
                // IndexMap equality ignores insertion order.
                let mut bindings: Vec<_> = substitution.iter().collect();
                bindings.sort_unstable_by_key(|(name, _)| *name);
                bindings.hash(state);
            }
            Self::MergeFn { function, .. } => function.hash(state),
            Self::Congr { child_index, .. } | Self::Proj { child_index, .. } => {
                child_index.hash(state)
            }
            _ => {}
        }
    }
}

impl RawProofStore {
    pub(super) fn add_proof(&mut self, proof: RawProof) -> RawProofId {
        if let Some(id) = self.store.get_index_of(&proof) {
            return RawProofId::from_usize(id);
        }
        self.store.insert(proof);
        RawProofId::from_usize(self.store.len() - 1)
    }
}

impl ProofStore {
    /// Get the term DAG used by this proof store.
    pub fn term_dag(&self) -> &TermDag {
        &self.term_dag
    }

    /// Intern terms used by proofs and their checking context.
    pub fn term_dag_mut(&mut self) -> &mut TermDag {
        &mut self.term_dag
    }

    /// Recompute a container term's canonical form by applying the constructor
    /// validator registered for its head (the container's own term normalizer).
    /// Non-container terms, and heads with no validator, are returned unchanged.
    pub(super) fn normalize_container(&mut self, term_id: TermId) -> TermId {
        let Term::App(head, args) = self.term_dag.get(term_id).clone() else {
            return term_id;
        };
        let Some(validator) = self.container_normalizers.get(&head).cloned() else {
            return term_id;
        };
        validator(&mut self.term_dag, &args).unwrap_or(term_id)
    }

    /// Get the [`Proof`] with the given id.
    /// Panics if the id is invalid (if it came from another proof store, for example).
    pub fn get(&self, proof_id: ProofId) -> &Proof {
        &self.id_to_proof[proof_id]
    }

    /// Every proof in the store, by id.
    pub fn proofs(&self) -> impl Iterator<Item = (ProofId, &Proof)> {
        self.id_to_proof.iter()
    }

    /// Format a proof as one parenthesized s-expression containing its local
    /// bindings and final proof term.
    pub fn proof_to_string(&self, proof_id: ProofId) -> String {
        let mut dag = self.term_dag.clone();
        let mut cache = HashMap::default();
        let proof = self.proof_to_term_for_printing(&mut dag, proof_id, &mut cache);
        format!("(\n{}\n)", proof_term_to_string(&dag, proof))
    }

    /// An empty store over `term_dag`. The caller supplies trusted container
    /// normalizers by constructor head and the base-value constructor heads
    /// whose applications to base values are self-evident.
    pub fn new(
        term_dag: TermDag,
        container_normalizers: HashMap<String, PrimitiveValidator>,
        prim_value_constructors: HashSet<String>,
    ) -> ProofStore {
        ProofStore {
            term_dag,
            id_to_proof: DenseIdMap::new(),
            container_normalizers,
            prim_value_constructors,
        }
    }

    /// The child of an application term at `child_index`. Panics when the term
    /// is not an application, or has no such child.
    pub(super) fn term_child(&self, term_id: TermId, child_index: usize) -> TermId {
        let Term::App(head, args) = self.term_dag.get(term_id) else {
            panic!("projection requires an application term");
        };
        *args.get(child_index).unwrap_or_else(|| {
            panic!(
                "projection index {child_index} out of bounds for {head} with {} children",
                args.len()
            )
        })
    }

    pub(super) fn replace_term_child(
        &mut self,
        term_id: TermId,
        child_index: usize,
        new_child: TermId,
    ) -> TermId {
        let term = self.term_dag.get(term_id).clone();
        let Term::App(head, args) = term else {
            panic!("congruence requires an application term");
        };
        assert!(
            child_index < args.len(),
            "congruence child index {child_index} out of bounds for term with {} children",
            args.len()
        );

        let updated_children: Vec<TermId> = args
            .iter()
            .enumerate()
            .map(|(idx, child_id)| {
                if idx == child_index {
                    new_child
                } else {
                    *child_id
                }
            })
            .collect();

        self.term_dag.app(head.clone(), updated_children)
    }

    fn proof_to_term_for_printing(
        &self,
        dag: &mut TermDag,
        proof_id: ProofId,
        cache: &mut HashMap<ProofId, TermId>,
    ) -> TermId {
        if let Some(&term_id) = cache.get(&proof_id) {
            return term_id;
        }

        let proof = &self.id_to_proof[proof_id];

        let term_id = proof.to_term(
            dag,
            |term| term,
            |dag, premise| self.proof_to_term_for_printing(dag, premise, cache),
        );

        cache.insert(proof_id, term_id);
        term_id
    }
}

impl Proof {
    /// Render one step, mapping its terms and obtaining rendered premises from the caller.
    pub fn to_term(
        &self,
        dag: &mut TermDag,
        term: impl Fn(TermId) -> TermId,
        mut premise: impl FnMut(&mut TermDag, ProofId) -> TermId,
    ) -> TermId {
        // Helper to create (= lhs rhs) term
        let make_equality = |dag: &mut TermDag, lhs: TermId, rhs: TermId| -> TermId {
            dag.app("=".to_string(), vec![lhs, rhs])
        };

        match &self.justification {
            Justification::Fiat => {
                let equality = make_equality(dag, term(self.lhs()), term(self.rhs()));
                dag.app("Fiat".to_string(), vec![equality])
            }
            Justification::Rule {
                name,
                premise_proofs,
                substitution,
            } => {
                let equality = make_equality(dag, term(self.lhs()), term(self.rhs()));
                let name_literal = dag.lit(Literal::String(name.clone()));
                let name_term = dag.app("name".to_string(), vec![name_literal]);

                let premise_terms: Vec<TermId> = premise_proofs
                    .iter()
                    .map(|pid| premise(dag, *pid))
                    .collect();
                let premises_term = dag.app("premises".to_string(), premise_terms);

                let substitution_terms: Vec<TermId> = substitution
                    .iter()
                    .map(|(var, term_id)| dag.app(var.clone(), vec![term(*term_id)]))
                    .collect();
                let substitution_term = dag.app("substitution".to_string(), substitution_terms);

                dag.app(
                    "Rule".to_string(),
                    vec![equality, name_term, premises_term, substitution_term],
                )
            }
            Justification::MergeFn {
                function,
                old_proof,
                new_proof,
            } => {
                let equality = make_equality(dag, term(self.lhs()), term(self.rhs()));
                let old_term_id = premise(dag, *old_proof);
                let new_term_id = premise(dag, *new_proof);
                let function_term = dag.var(function.clone());
                dag.app(
                    "Merge".to_string(),
                    vec![equality, function_term, old_term_id, new_term_id],
                )
            }
            Justification::Trans(left, right) => {
                let equality = make_equality(dag, term(self.lhs()), term(self.rhs()));
                let left_term_id = premise(dag, *left);
                let right_term_id = premise(dag, *right);
                dag.app(
                    "Trans".to_string(),
                    vec![equality, left_term_id, right_term_id],
                )
            }
            Justification::Sym(inner) => {
                let equality = make_equality(dag, term(self.lhs()), term(self.rhs()));
                let inner_term_id = premise(dag, *inner);
                dag.app("Sym".to_string(), vec![equality, inner_term_id])
            }
            Justification::Congr {
                proof: base,
                child_index,
                child_proof,
            } => {
                let equality = make_equality(dag, term(self.lhs()), term(self.rhs()));
                let base_term_id = premise(dag, *base);
                let child_term_id = premise(dag, *child_proof);
                let index_term = dag.lit(Literal::Int(*child_index as i64));
                dag.app(
                    "Congr".to_string(),
                    vec![equality, base_term_id, child_term_id, index_term],
                )
            }
            Justification::Proj {
                proof: base,
                child_index,
            } => {
                let equality = make_equality(dag, term(self.lhs()), term(self.rhs()));
                let base_term_id = premise(dag, *base);
                let index_term = dag.lit(Literal::Int(*child_index as i64));
                dag.app("Proj".to_string(), vec![equality, base_term_id, index_term])
            }
            Justification::ContainerNormalize { proof: inner } => {
                let equality = make_equality(dag, term(self.lhs()), term(self.rhs()));
                let inner_term_id = premise(dag, *inner);
                dag.app(
                    "ContainerNormalize".to_string(),
                    vec![equality, inner_term_id],
                )
            }
            Justification::Eval => dag.app("Eval".to_string(), vec![]),
        }
    }

    /// Construct an unchecked proof step.
    pub fn new(proposition: Proposition, justification: Justification) -> Self {
        Self {
            proposition,
            justification,
        }
    }

    /// Get the proposition the proof proves
    pub fn proposition(&self) -> &Proposition {
        &self.proposition
    }

    /// Get the left-hand side of the proven equality
    pub fn lhs(&self) -> TermId {
        self.proposition.lhs()
    }
    /// Get the right-hand side of the proven equality
    pub fn rhs(&self) -> TermId {
        self.proposition.rhs()
    }

    /// Get the justification for the proof
    pub fn justification(&self) -> &Justification {
        &self.justification
    }
}

/// A packed row unpacks to exactly the composition its skeleton states. The
/// compositions below are written out by hand rather than generated, so they are
/// an oracle rather than a second copy of the instantiation.
///
/// [`RawProofStore::add_proof`] hash-conses, so the unpacked row and the
/// hand-written chain land on the same [`RawProofId`] exactly when they are the
/// same tree, which is where `assert_agree` compares them.
#[cfg(test)]
mod tests {
    use super::*;
    use crate::proofs::congruence_lifting::{CongruenceLifter, ProofBuilder, Synthesis};

    /// A step that names a child it does not start at is rejected rather than
    /// minting a proof of an equality nothing established.
    #[test]
    #[should_panic(expected = "congruence step 1 does not start at that child")]
    fn a_congruence_step_at_the_wrong_child_is_rejected() {
        let mut raw = RawProofStore::default();
        let [a, b, c] = ["a", "b", "c"].map(|name| raw.term_dag.app(name.to_string(), vec![]));
        let app = raw.term_dag.app("f".to_string(), vec![a, b]);
        let row = raw.add_proof(RawProof::Fiat(app, app));
        let step = raw.add_proof(RawProof::Fiat(a, c));
        let wrong = raw.add_proof(RawProof::Congr(row, 1, step));
        let mut store =
            ProofStore::new(raw.term_dag.clone(), HashMap::default(), HashSet::default());
        let mut proof_ids = DenseIdMap::new();
        let mut synthesis = Synthesis::default();
        CongruenceLifter::new(&[], &HashMap::default(), &raw, &mut proof_ids).proof(
            &mut ProofBuilder {
                store: &mut store,
                synthesis: &mut synthesis,
            },
            wrong,
        );
    }

    /// A store holding one `Fiat` over the term `f(a, b)`, treated as a value
    /// term so the checker accepts it, plus that proof's id.
    fn store_over_an_application() -> (ProofStore, ProofId, Vec<TermId>) {
        let mut term_dag = TermDag::default();
        let children: Vec<TermId> = ["a", "b"]
            .iter()
            .map(|name| term_dag.app((*name).to_string(), vec![]))
            .collect();
        let app = term_dag.app("f".to_string(), children.clone());
        let value_heads: HashSet<String> = ["f", "a", "b"].iter().map(|h| h.to_string()).collect();
        let mut store = ProofStore::new(term_dag, HashMap::default(), value_heads);
        let base = store.id_to_proof.push(Proof {
            proposition: Proposition::new(app, app),
            justification: Justification::Fiat,
        });
        (store, base, children)
    }

    /// A projection over a row's proof states — and checks as — the reflexivity
    /// of the child it names.
    #[test]
    fn a_projection_states_the_child_it_names() {
        for (child_index, child) in [0, 1].into_iter().zip(["(a)", "(b)"]) {
            let (mut store, base, children) = store_over_an_application();
            let proj = store.id_to_proof.push(Proof {
                proposition: Proposition::new(children[child_index], children[child_index]),
                justification: Justification::Proj {
                    proof: base,
                    child_index,
                },
            });
            let checked = store.check_proof(proj, &[]).expect("a valid projection");
            assert_eq!(
                store.term_dag.to_string(checked.lhs()),
                child,
                "projecting child {child_index} proves that child reflexive"
            );
            assert_eq!(checked.lhs(), checked.rhs());
        }
    }

    /// The checker rejects a projection whose conclusion is not the named
    /// child's reflexivity, and one whose index the term has no child at.
    #[test]
    fn a_projection_of_the_wrong_child_is_rejected() {
        let (mut store, base, children) = store_over_an_application();
        let wrong = store.id_to_proof.push(Proof {
            proposition: Proposition::new(children[1], children[1]),
            justification: Justification::Proj {
                proof: base,
                child_index: 0,
            },
        });
        let err = store.check_proof(wrong, &[]).unwrap_err().to_string();
        assert!(
            err.contains("projection error"),
            "the wrong child should be a projection error, got {err}"
        );

        let out_of_range = store.id_to_proof.push(Proof {
            proposition: Proposition::new(children[0], children[0]),
            justification: Justification::Proj {
                proof: base,
                child_index: 2,
            },
        });
        let err = store
            .check_proof(out_of_range, &[])
            .unwrap_err()
            .to_string();
        assert!(
            err.contains("child index 2 out of bounds"),
            "an out-of-range index should say so, got {err}"
        );

        let literal = store.term_dag.lit(Literal::Int(1));
        let over_a_literal = store.id_to_proof.push(Proof {
            proposition: Proposition::new(literal, literal),
            justification: Justification::Fiat,
        });
        let not_an_app = store.id_to_proof.push(Proof {
            proposition: Proposition::new(literal, literal),
            justification: Justification::Proj {
                proof: over_a_literal,
                child_index: 0,
            },
        });
        let err = store.check_proof(not_an_app, &[]).unwrap_err().to_string();
        assert!(
            err.contains("not a function application"),
            "a literal has no child to project, got {err}"
        );
    }
}
