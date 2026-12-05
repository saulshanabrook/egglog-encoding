//! Proof encoding helper functions that handle
//! naming, headers, and checking whether a program supports proof encoding.

use std::path::Path;
use std::sync::Arc;

use egglog_concurrency::ReadOptimizedLock;

use crate::{
    ArcSort, EGraph, TypeInfo, Value,
    ast::{
        FunctionRole, GenericCommand, ResolvedAction, ResolvedCommand, ResolvedExpr,
        ResolvedExprExt, ResolvedFact, Span,
    },
    core::ResolvedCall,
    proofs::proof_checker::is_container_side_condition,
    util::{FreshGen, HashMap, HashSet, SymbolGen},
};

/// Holds all the names used in proof encoding.
/// We need fresh names that don't collide with user-defined names.
/// All of these names should be generated with the single global [`SymbolGen`].
#[derive(Clone)]
pub(crate) struct EncodingNames {
    pub(crate) proof_datatype: String,
    /// Prefix of value-based fiat constructors in structural proof records.
    pub(crate) fiat_prefix: String,
    /// The fiat justification of a top-level `union`, which names the global
    /// action it came from rather than its two endpoints.
    pub(crate) fiat_union_constructor: String,
    /// The fiat justification that a term a top-level action built exists, which
    /// names where that term is written rather than naming the term.
    pub(crate) fiat_term_constructor: String,
    /// Prefix of structural rule records carrying their premises inline.
    pub(crate) rule_fused_prefix: String,
    /// A later proof of the same head: the previous column's rule proof plus one
    /// canonicalization bridge.
    pub(crate) rule_link_constructor: String,
    /// Prefix of packed structural records carrying a [`Skeleton`].
    pub(crate) packed_prefix: String,
    pub(crate) merge_fn_idx_constructor: String,
    pub(crate) merge_fn_row_constructor: String,
    pub(crate) eq_trans_constructor: String,
    pub(crate) eq_sym_constructor: String,
    pub(crate) congr_constructor: String,
    pub(crate) congr_all_constructor: String,
    pub(crate) proj_constructor: String,
    /// Prefix of structural records identifying a source body primitive call.
    pub(crate) proj_prim_prefix: String,
    pub(crate) container_normalize_constructor: String,
    pub(crate) eval_constructor: String,
    // Ruleset names
    pub(crate) path_compress_ruleset_name: String,
    pub(crate) rebuilding_ruleset_name: String,
    pub(crate) rebuilding_cleanup_ruleset_name: String,
    pub(crate) subsume_ruleset_name: String,
    // Per-function fresh names
}

/// An equality composition used when decoding structural proof records.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(crate) enum ProofTree<L> {
    Leaf(L),
    Sym(Box<ProofTree<L>>),
    Trans(Box<ProofTree<L>>, Box<ProofTree<L>>),
    /// The child position the step rewrites.
    Congr(Box<ProofTree<L>>, usize, Box<ProofTree<L>>),
    /// The child position projected out of the inner proof's right-hand side.
    Proj(Box<ProofTree<L>>, usize),
}

/// The composition one packed proof row stands for, written over the row's own
/// proof columns: a leaf is the proof in a column. A column a composition
/// reaches twice is named twice and carried once; a column it does not reach is
/// carried and never read.
///
/// A packed row carries [`Skeleton::spelling`] in its first column, so the site
/// writing the row and the unpacking that reads it work from one statement of
/// the composition.
pub(crate) type Skeleton = ProofTree<usize>;

impl<L> ProofTree<L> {
    pub(crate) fn sym(self) -> Self {
        ProofTree::Sym(Box::new(self))
    }

    pub(crate) fn trans(self, rhs: Self) -> Self {
        ProofTree::Trans(Box::new(self), Box::new(rhs))
    }

    /// This composition with one more congruence step, rewriting the child at
    /// position `child` by the proof `step` reaches.
    pub(crate) fn congr(self, child: usize, step: Self) -> Self {
        ProofTree::Congr(Box::new(self), child, Box::new(step))
    }

    /// The reflexive proof of this composition's child at position `child`.
    pub(crate) fn proj(self, child: usize) -> Self {
        ProofTree::Proj(Box::new(self), child)
    }
}

impl Skeleton {
    /// How many columns the row has.
    pub(crate) fn width(&self) -> usize {
        match self {
            ProofTree::Leaf(column) => column + 1,
            ProofTree::Sym(inner) | ProofTree::Proj(inner, _) => inner.width(),
            ProofTree::Trans(left, right) | ProofTree::Congr(left, _, right) => {
                left.width().max(right.width())
            }
        }
    }

    /// This skeleton with `column` read as the identity. `None` when that
    /// leaves nothing to state: the skeleton is that column, or every step it
    /// keeps rests on one that is — so a caller must not drop the column the
    /// whole composition stands on.
    ///
    /// The result proves what this skeleton does exactly when the column's
    /// proof is reflexive, which is the caller's to establish (see
    /// [`DropReflexiveStep`]). A projection is the one node whose conclusion is
    /// not its base's, so `None` under one would read as the identity while
    /// standing for the projected child: no skeleton may rest a projection on
    /// the dropped column alone.
    pub(crate) fn without_column(&self, column: usize) -> Option<Skeleton> {
        match self {
            ProofTree::Leaf(named) => (*named != column).then_some(ProofTree::Leaf(*named)),
            ProofTree::Sym(inner) => Some(inner.without_column(column)?.sym()),
            ProofTree::Trans(left, right) => {
                match (left.without_column(column), right.without_column(column)) {
                    (Some(left), Some(right)) => Some(left.trans(right)),
                    (left, right) => left.or(right),
                }
            }
            ProofTree::Congr(base, child, step) => match step.without_column(column) {
                Some(step) => {
                    let base = base.without_column(column);
                    debug_assert!(
                        base.is_some(),
                        "{self:?} rests its congruence base on column {column} alone while \
                         keeping the step, so dropping the column would lose the step's rewrite"
                    );
                    Some(base?.congr(*child, step))
                }
                None => base.without_column(column),
            },
            ProofTree::Proj(base, child) => {
                let base = base.without_column(column);
                debug_assert!(
                    base.is_some(),
                    "{self:?} rests its projection on column {column} alone, so dropping the \
                     column would read as the identity of the projected child"
                );
                Some(base?.proj(*child))
            }
        }
    }

    /// This skeleton as the string a packed row carries: its nodes in prefix
    /// order, one `_`-separated token each — `sym`, `trans`, `congr`, `proj`,
    /// `p<column>` for a column, and a bare number for a congruence's or
    /// projection's child position. Panics unless [`Self::from_spelling`] reads
    /// it back, since that is all unpacking has to go on.
    pub(crate) fn spelling(&self) -> String {
        let mut tokens = vec![];
        self.spell(&mut tokens);
        let spelling = tokens.join("_");
        assert_eq!(
            Skeleton::from_spelling(&spelling).as_ref(),
            Some(self),
            "{spelling} does not spell {self:?}"
        );
        spelling
    }

    fn spell(&self, tokens: &mut Vec<String>) {
        match self {
            ProofTree::Leaf(column) => tokens.push(format!("p{column}")),
            ProofTree::Sym(inner) => {
                tokens.push("sym".to_string());
                inner.spell(tokens);
            }
            ProofTree::Trans(left, right) => {
                tokens.push("trans".to_string());
                left.spell(tokens);
                right.spell(tokens);
            }
            ProofTree::Congr(base, child, step) => {
                tokens.push("congr".to_string());
                base.spell(tokens);
                tokens.push(child.to_string());
                step.spell(tokens);
            }
            ProofTree::Proj(base, child) => {
                tokens.push("proj".to_string());
                base.spell(tokens);
                tokens.push(child.to_string());
            }
        }
    }

    /// The skeleton [`Self::spelling`] writes as `spelling`, or `None` when the
    /// string is not one. A column may be named more than once, or not at all,
    /// so how many columns the row has is the reader's to check against
    /// [`Self::width`].
    pub(crate) fn from_spelling(spelling: &str) -> Option<Skeleton> {
        let mut tokens = spelling.split('_');
        let skeleton = Skeleton::read(&mut tokens)?;
        tokens.next().is_none().then_some(skeleton)
    }

    fn read<'a>(tokens: &mut impl Iterator<Item = &'a str>) -> Option<Skeleton> {
        match tokens.next()? {
            "sym" => Some(Skeleton::read(tokens)?.sym()),
            "trans" => {
                let left = Skeleton::read(tokens)?;
                Some(left.trans(Skeleton::read(tokens)?))
            }
            "congr" => {
                let base = Skeleton::read(tokens)?;
                let child = tokens.next()?.parse().ok()?;
                Some(base.congr(child, Skeleton::read(tokens)?))
            }
            "proj" => {
                let base = Skeleton::read(tokens)?;
                Some(base.proj(tokens.next()?.parse().ok()?))
            }
            token => Some(ProofTree::Leaf(token.strip_prefix('p')?.parse().ok()?)),
        }
    }
}

impl EncodingNames {
    /// The fiat justification whose two endpoints are values of `sort`.
    #[cfg(test)]
    pub(crate) fn fiat(&self, sort: &str) -> String {
        format!("{}_{sort}", self.fiat_prefix)
    }

    /// Whether `head` names a fiat constructor.
    pub(crate) fn is_fiat(&self, head: &str) -> bool {
        head.strip_prefix(&self.fiat_prefix)
            .is_some_and(|sort| sort.starts_with('_'))
    }

    /// The argument count `head` carries, when it is one of
    /// the primitive-projection constructors.
    pub(crate) fn proj_prim_args(&self, head: &str) -> Option<usize> {
        head.strip_prefix(&self.proj_prim_prefix)?
            .strip_prefix('_')?
            .parse()
            .ok()
    }

    /// The premise count `head` carries inline, when it is one of
    /// the inline rule constructors.
    pub(crate) fn fused_rule_arity(&self, head: &str) -> Option<usize> {
        head.strip_prefix(&self.rule_fused_prefix)?
            .strip_prefix('_')?
            .parse()
            .ok()
    }

    /// The packed proof constructor carrying a [`Skeleton`] over `columns` proof
    /// columns.
    #[cfg(test)]
    pub(crate) fn packed_proof(&self, columns: usize) -> String {
        format!("{}_{columns}", self.packed_prefix)
    }

    /// The proof-column count `head` carries, when it is one of
    /// the packed structural constructors.
    pub(crate) fn packed_proof_columns(&self, head: &str) -> Option<usize> {
        head.strip_prefix(&self.packed_prefix)?
            .strip_prefix('_')?
            .parse()
            .ok()
    }

    pub(crate) fn new(symbol_gen: &mut SymbolGen) -> Self {
        Self {
            proof_datatype: symbol_gen.fresh("Proof"),
            fiat_prefix: symbol_gen.fresh("Fiat"),
            fiat_union_constructor: symbol_gen.fresh("FiatUnion"),
            fiat_term_constructor: symbol_gen.fresh("FiatTerm"),
            rule_fused_prefix: symbol_gen.fresh("Rule"),
            rule_link_constructor: symbol_gen.fresh("RuleLink"),
            packed_prefix: symbol_gen.fresh("Packed"),
            merge_fn_idx_constructor: symbol_gen.fresh("MergeIdx"),
            merge_fn_row_constructor: symbol_gen.fresh("MergeRow"),
            eq_trans_constructor: symbol_gen.fresh("Trans"),
            eq_sym_constructor: symbol_gen.fresh("Sym"),
            congr_constructor: symbol_gen.fresh("Congr"),
            congr_all_constructor: symbol_gen.fresh("CongrAll"),
            proj_constructor: symbol_gen.fresh("Proj"),
            proj_prim_prefix: symbol_gen.fresh("ProjPrim"),
            container_normalize_constructor: symbol_gen.fresh("ContainerNormalize"),
            eval_constructor: symbol_gen.fresh("Eval"),
            path_compress_ruleset_name: symbol_gen.fresh("parent"),
            rebuilding_ruleset_name: symbol_gen.fresh("rebuilding"),
            rebuilding_cleanup_ruleset_name: symbol_gen.fresh("rebuilding_cleanup"),
            subsume_ruleset_name: symbol_gen.fresh("subsume_ruleset"),
        }
    }
}

pub fn file_supports_proofs(path: &Path) -> bool {
    file_supports_proofs_with_egraph(path, EGraph::default())
}

/// Reads a file, resolves it with the provided e-graph, and checks that its
/// commands support the proof encoding.
pub fn file_supports_proofs_with_egraph(path: &Path, mut egraph: EGraph) -> bool {
    let contents = match std::fs::read_to_string(path) {
        Ok(contents) => contents,
        Err(_) => return false,
    };

    let canonical = match std::fs::canonicalize(path) {
        Ok(canonical) => canonical,
        Err(_) => return false,
    };

    let filename = canonical.to_string_lossy().into_owned();
    let desugared = match egraph.resolve_program(Some(filename.clone()), &contents) {
        Ok(commands) => commands,
        Err(_) => return false,
    };

    program_supports_proofs(&desugared, &egraph.type_info)
}

/// Reasons why a command doesn't support proof encoding
#[derive(Debug, Clone, thiserror::Error)]
pub enum ProofEncodingUnsupportedReason {
    #[error("primitive `{0}` lacks a validator function")]
    PrimitiveWithoutValidator(String),
    #[error(
        "a declared index names a user function, which the term/proof encoding replaces with a view whose columns differ; the encoding does not yet rewrite index declarations"
    )]
    IndexDeclaration,
    #[error(
        "action contains a function lookup. Finding the output of a function is only supported in queries."
    )]
    FunctionLookupInAction,
    #[error(
        "a container constructed in the query (a container-producing primitive result) is used in the actions. A query-built container is a side condition with no carryable proof, so it cannot be carried into an action."
    )]
    ContainerCreatedInQueryUsedInAction,
    #[error(
        "a rule premise proves an equality about a container the query itself built (a container-producing primitive result), or about a value read out of one. No view row names that value, so the encoding has no row to project its reflexive proof out of; match the value with an atom instead."
    )]
    ContainerCreatedInQueryProvedAbout,
    #[error(
        "a rule premise proves an equality about an eq-sort value a primitive computed without being handed a container to read it out of. No view row names that value, so the encoding has no row to project its reflexive proof out of; match the value with an atom instead."
    )]
    EqSortPrimitiveResultWithoutContainer,
    #[error(
        "a primitive whose result could come from more than one of its container arguments is \
         not supported by proof encoding. The proof projects the element out of one container, \
         so which one has to be unambiguous."
    )]
    ElementFromSeveralContainers,
    #[error(
        "sort has a presort (custom sort container implementation). Custom sorts are not supported by proof encoding."
    )]
    SortWithPresort,
    #[error(
        "sort has a :internal-uf annotation. The :internal-uf annotation is used internally by term encoding and cannot be specified manually in proof mode."
    )]
    SortWithUfAnnotation,
    #[error("user-defined commands are not supported.")]
    UserDefinedCommand,
    #[error("`output` commands are not supported when proofs are enabled.")]
    OutputCommand,
    #[error(
        "container-valued global bindings are not supported by the term/proof encoding; bind the container inside a rule instead"
    )]
    LetBindingWithContainer,
    #[error(
        "rule uses `:unsafe-seminaive`. Arbitrary RHS database reads are not representable by the term/proof encoding."
    )]
    UnsafeSeminaive,
    #[error(
        "rule uses `:naive` with an eq-sort primitive in the body. Proof encoding can only look up proofs for primitive eq-sort fact results under seminaive-safe query evaluation."
    )]
    NaiveEqSortPrimitiveFact,
    #[error("tuple-output functions are not supported by the term/proof encoding.")]
    TupleOutputFunction,
    #[error(
        "a user-written `begin` block (or `(let <var> (begin ...))`) is not supported by the term/proof encoding, which models top-level actions individually. Write the actions at the top level instead."
    )]
    UserWrittenBeginBlock,
    #[error(
        "a `:merge` action block (actions before the result value) is not supported by the term/proof encoding."
    )]
    MergeActionBlock,
    #[error(
        "eq-sort-output `:no-merge` functions are not supported by the term/proof encoding (their conflict check needs union-find leaders); run without term/proof encoding, or give the function a `:merge` (e.g. `:merge old`). Primitive/`Unit`-output `:no-merge` functions are supported."
    )]
    NoMergeEqSortFunction,
}

/// Checks whether a desugared program supports proof encoding.
pub fn program_supports_proofs(commands: &[ResolvedCommand], type_info: &TypeInfo) -> bool {
    for command in commands {
        if let Err(reason) = command_supports_proof_encoding(command, type_info, true) {
            let cmd = command.to_string();
            log::debug!(
                "program does not support proofs: {reason}\n  command: {}",
                &cmd[..cmd.len().min(160)]
            );
            return false;
        }
    }
    true
}

/// The name of the first primitive in `expr` without a validator, if any.
fn expr_primitive_without_validator(expr: &ResolvedExpr) -> Option<String> {
    use crate::ast::GenericExpr;
    use crate::core::ResolvedCall;

    let mut missing = None;
    expr.walk(
        &mut |e| {
            if let GenericExpr::Call(_, ResolvedCall::Primitive(prim), _) = e
                && prim.validator().is_none()
            {
                missing.get_or_insert_with(|| prim.name().to_owned());
            }
        },
        &mut |_| {},
    );
    missing
}

/// Check if an action contains non-global function lookups in any of its expressions
fn action_has_function_lookup(action: &ResolvedAction, type_info: &TypeInfo) -> bool {
    let mut has_lookup = false;
    action.clone().visit_exprs(&mut |expr| {
        if type_info.expr_has_function_lookup(&expr).is_some() {
            has_lookup = true;
        }
        expr
    });
    has_lookup
}

/// Whether a fact contains a primitive call whose result is an eq-sort or
/// container value.
fn fact_has_eq_sort_primitive_result(fact: &ResolvedFact) -> bool {
    let mut has_eq_sort_primitive = false;
    fact.clone().visit_exprs(&mut |expr| {
        if let ResolvedExpr::Call(_, ResolvedCall::Primitive(prim), _) = &expr
            && (prim.output().is_eq_sort() || prim.output().is_eq_container_sort())
        {
            has_eq_sort_primitive = true;
        }
        expr
    });
    has_eq_sort_primitive
}

/// Whether `expr`'s premise proof is a reflexive fiat over a base value: a
/// literal, a base-sorted variable, or a base-output primitive over those.
/// `is_global` marks a variable naming a global, whose value no gated fact may
/// depend on (see [`recomputable_premises`]).
fn is_base_value_expr(expr: &ResolvedExpr, is_global: &dyn Fn(&str) -> bool) -> bool {
    let is_base = |sort: &ArcSort| !sort.is_eq_sort() && !sort.is_eq_container_sort();
    match expr {
        ResolvedExpr::Lit(..) => true,
        ResolvedExpr::Var(_, var) => is_base(&var.sort) && !is_global(&var.name),
        ResolvedExpr::Call(_, ResolvedCall::Primitive(prim), args) => {
            is_base(prim.output()) && args.iter().all(|arg| is_base_value_expr(arg, is_global))
        }
        ResolvedExpr::Call(..) => false,
    }
}

/// Whether every variable `expr` reads is in `bound`.
fn reads_only(expr: &ResolvedExpr, bound: &HashSet<String>) -> bool {
    match expr {
        ResolvedExpr::Lit(..) => true,
        ResolvedExpr::Var(_, var) => bound.contains(&var.name),
        ResolvedExpr::Call(_, _, args) => args.iter().all(|arg| reads_only(arg, bound)),
    }
}

/// Record every variable `expr` mentions as bound.
fn bind_vars(expr: &ResolvedExpr, bound: &mut HashSet<String>) {
    match expr {
        ResolvedExpr::Lit(..) => {}
        ResolvedExpr::Var(_, var) => {
            bound.insert(var.name.clone());
        }
        ResolvedExpr::Call(_, _, args) => args.iter().for_each(|arg| bind_vars(arg, bound)),
    }
}

/// Which of a rule body's facts the encoding stores no premise proof for: the
/// premise is a reflexive fiat over a base value, which proof lifting
/// recomputes by evaluating the fact against the bindings the earlier facts
/// give. Answered per fact, in body order, since a fact is only recomputable
/// once one of its sides reads nothing but variables the body has already bound.
///
/// Source-premise reconstruction and lifting must describe globals consistently. `remove_globals`
/// rewrites a global reference into a lookup call, which is not a base value, so
/// lifting — which sees the rule from before that pass — reports a global's
/// variable through `is_global` to reach the same answer.
pub(crate) fn recomputable_premises(
    body: &[ResolvedFact],
    is_global: &dyn Fn(&str) -> bool,
) -> Vec<bool> {
    let mut bound: HashSet<String> = HashSet::default();
    let mut out = Vec::with_capacity(body.len());
    for fact in body {
        // A side is usable when it evaluates here, or is the bare variable
        // unification binds from the proposition.
        let usable = |expr: &ResolvedExpr, bound: &HashSet<String>| {
            reads_only(expr, bound) || matches!(expr, ResolvedExpr::Var(..))
        };
        let recomputable = !is_container_side_condition(fact)
            && match fact {
                ResolvedFact::Fact(expr) => {
                    is_base_value_expr(expr, is_global) && reads_only(expr, &bound)
                }
                ResolvedFact::Eq(_, lhs, rhs) => {
                    is_base_value_expr(lhs, is_global)
                        && is_base_value_expr(rhs, is_global)
                        && usable(lhs, &bound)
                        && usable(rhs, &bound)
                        && (reads_only(lhs, &bound) || reads_only(rhs, &bound))
                }
            };
        out.push(recomputable);
        match fact {
            ResolvedFact::Fact(expr) => bind_vars(expr, &mut bound),
            ResolvedFact::Eq(_, lhs, rhs) => {
                bind_vars(lhs, &mut bound);
                bind_vars(rhs, &mut bound);
            }
        }
    }
    out
}

/// Whether `sort` is a container that can hold an element of `element`.
pub(super) fn holds_sort(sort: &ArcSort, element: &str) -> bool {
    sort.is_eq_container_sort()
        && sort
            .inner_sorts()
            .iter()
            .any(|inner| inner.name() == element || holds_sort(inner, element))
}

/// Whether `expr` is a container-producing primitive call — the query computing
/// a container rather than reading one out of the database.
fn builds_a_container(expr: &ResolvedExpr) -> bool {
    matches!(
        expr,
        ResolvedExpr::Call(_, ResolvedCall::Primitive(prim), _)
            if prim.output().is_eq_container_sort()
    )
}

/// The variables a rule body binds to a container the query builds.
fn query_built_containers(body: &[ResolvedFact]) -> Vec<String> {
    let mut built = Vec::new();
    for fact in body {
        if let ResolvedFact::Eq(_, lhs, rhs) = fact {
            for (var_side, call_side) in [(lhs, rhs), (rhs, lhs)] {
                if let ResolvedExpr::Var(_, v) = var_side
                    && builds_a_container(call_side)
                {
                    built.push(v.name.clone());
                }
            }
        }
    }
    built
}

/// One value a rule body binds: a variable, or one occurrence of a call the
/// query evaluates. Two occurrences of the same call are two values, as they
/// are to the encoder.
#[derive(Clone, PartialEq, Eq, Hash)]
enum BodyValue {
    Var(String),
    Call(usize),
}

/// What one body expression contributes to a [`BodyAnchorScan`].
struct Scanned {
    /// The value the expression denotes.
    value: BodyValue,
    /// Whether its proof proves `t = t`.
    reflexive: bool,
    /// When that proof is a reflexive anchor, the reason to report if the body
    /// turns out to supply none.
    anchor: Option<ProofEncodingUnsupportedReason>,
}

/// The existence witnesses a rule body supplies and its premises require.
#[derive(Default)]
struct BodyAnchorScan {
    /// Values a view atom's row proof reaches.
    rows: HashSet<BodyValue>,
    /// Values the body's equalities force equal, so either one's anchor serves
    /// both.
    aliases: Vec<(BodyValue, BodyValue)>,
    /// A value a primitive read out of a container, and the arguments it could
    /// have come out of.
    elements: HashMap<BodyValue, Vec<BodyValue>>,
    /// The anchors the body's premises read, with [`Scanned::anchor`]'s reason.
    requests: Vec<(BodyValue, ProofEncodingUnsupportedReason)>,
    /// Calls scanned so far, numbering [`BodyValue::Call`].
    calls: usize,
}

impl BodyAnchorScan {
    fn scan(body: &[ResolvedFact]) -> Self {
        let mut scan = Self::default();
        for fact in body {
            scan.fact(fact);
        }
        scan
    }

    fn fresh(&mut self) -> BodyValue {
        self.calls += 1;
        BodyValue::Call(self.calls)
    }

    fn fact(&mut self, fact: &ResolvedFact) {
        // A container side condition's premise is the `Eval` marker, which
        // reads no anchor.
        if is_container_side_condition(fact) {
            return;
        }
        match fact {
            // A custom function's view atom: its row proof is reflexive over the
            // whole application, so it reaches the arguments and the output.
            ResolvedFact::Eq(
                _,
                ResolvedExpr::Call(_, ResolvedCall::Func(func_type), args),
                ResolvedExpr::Var(_, out),
            ) if func_type.subtype == crate::ast::FunctionSubtype::Custom => {
                for arg in args {
                    let scanned = self.expr(arg);
                    self.rows.insert(scanned.value);
                }
                self.rows.insert(BodyValue::Var(out.name.clone()));
            }
            ResolvedFact::Eq(_, lhs, rhs) => {
                let (lhs, rhs) = (self.expr(lhs), self.expr(rhs));
                self.aliases.push((lhs.value, rhs.value.clone()));
                // The premise composes `Sym(left)` with `right` and drops
                // whichever side is reflexive, so the right-hand anchor is read
                // exactly when the left-hand proof is itself reflexive.
                if lhs.reflexive
                    && let Some(reason) = rhs.anchor
                {
                    self.requests.push((rhs.value, reason));
                }
            }
            // A guard's premise *is* its expression's proof: there is no second
            // side for the composition to drop it against, so the anchor is read
            // whenever the expression has one.
            ResolvedFact::Fact(expr) => {
                let scanned = self.expr(expr);
                if let Some(reason) = scanned.anchor {
                    self.requests.push((scanned.value, reason));
                }
            }
        }
    }

    fn expr(&mut self, expr: &ResolvedExpr) -> Scanned {
        match expr {
            // A literal is proved by a reflexive `Fiat`, which needs no anchor.
            ResolvedExpr::Lit(..) => Scanned {
                value: self.fresh(),
                reflexive: true,
                anchor: None,
            },
            // `remove_globals` reads a global reference off its FD view, whose
            // row proof reaches the value.
            ResolvedExpr::Var(_, var) if var.is_global_ref => {
                let value = BodyValue::Var(var.name.clone());
                self.rows.insert(value.clone());
                Scanned {
                    value,
                    reflexive: false,
                    anchor: None,
                }
            }
            ResolvedExpr::Var(_, var) => Scanned {
                value: BodyValue::Var(var.name.clone()),
                reflexive: true,
                anchor: if var.sort.is_eq_container_sort() {
                    Some(ProofEncodingUnsupportedReason::ContainerCreatedInQueryProvedAbout)
                } else if var.sort.is_eq_sort() {
                    Some(ProofEncodingUnsupportedReason::EqSortPrimitiveResultWithoutContainer)
                } else {
                    None
                },
            },
            ResolvedExpr::Call(_, call, args) => {
                let args: Vec<Scanned> = args.iter().map(|arg| self.expr(arg)).collect();
                let value = self.fresh();
                match call {
                    // A view atom: its row proof reads `eclass = f(children)`,
                    // reaching the call's own value and every argument.
                    ResolvedCall::Func(_) => {
                        self.rows.insert(value.clone());
                        self.rows.extend(args.into_iter().map(|arg| arg.value));
                        Scanned {
                            value,
                            reflexive: false,
                            anchor: None,
                        }
                    }
                    ResolvedCall::Primitive(prim) if prim.output().is_eq_container_sort() => {
                        Scanned {
                            value,
                            reflexive: false,
                            anchor: None,
                        }
                    }
                    // An eq-sort result is an element the primitive read out of
                    // whichever arguments can hold its sort.
                    ResolvedCall::Primitive(prim) if prim.output().is_eq_sort() => {
                        let containers: Vec<BodyValue> = prim
                            .input()
                            .iter()
                            .zip(&args)
                            .filter(|(sort, _)| holds_sort(sort, prim.output().name()))
                            .map(|(_, arg)| arg.value.clone())
                            .collect();
                        let anchor = if containers.is_empty() {
                            ProofEncodingUnsupportedReason::EqSortPrimitiveResultWithoutContainer
                        } else {
                            ProofEncodingUnsupportedReason::ContainerCreatedInQueryProvedAbout
                        };
                        self.elements.insert(value.clone(), containers);
                        Scanned {
                            value,
                            reflexive: true,
                            anchor: Some(anchor),
                        }
                    }
                    // A base result is a literal, proved by a reflexive `Fiat`.
                    ResolvedCall::Primitive(_) => Scanned {
                        value,
                        reflexive: true,
                        anchor: None,
                    },
                    ResolvedCall::Values(_) => Scanned {
                        value,
                        reflexive: false,
                        anchor: None,
                    },
                }
            }
        }
    }

    /// Every value the body's equalities relate to `value`, itself included.
    fn alias_class(&self, value: &BodyValue) -> HashSet<BodyValue> {
        let mut class: HashSet<BodyValue> = HashSet::default();
        let mut frontier = vec![value.clone()];
        while let Some(value) = frontier.pop() {
            if !class.insert(value.clone()) {
                continue;
            }
            for (left, right) in &self.aliases {
                if *left == value {
                    frontier.push(right.clone());
                } else if *right == value {
                    frontier.push(left.clone());
                }
            }
        }
        class
    }

    /// Whether an anchor for `value` can be projected out of a view row the body
    /// reads: one naming it, or one naming a container it was read out of.
    ///
    /// The encoder resolves an alias class to a single source and picks among
    /// several container reads arbitrarily, so a class of reads counts as
    /// anchored only when every read in it is.
    fn anchored(&self, value: &BodyValue, visiting: &mut HashSet<BodyValue>) -> bool {
        if !visiting.insert(value.clone()) {
            return false;
        }
        let class = self.alias_class(value);
        let reads: Vec<&Vec<BodyValue>> =
            class.iter().filter_map(|v| self.elements.get(v)).collect();
        let anchored = class.iter().any(|v| self.rows.contains(v))
            || (!reads.is_empty()
                && reads.iter().all(|containers| {
                    containers
                        .iter()
                        .any(|container| self.anchored(container, visiting))
                }));
        visiting.remove(value);
        anchored
    }
}

/// Why the encoding cannot prove a rule's body, if it cannot: a premise reads
/// the reflexive anchor of a value the query computed, which no view row names.
fn body_premise_without_anchor(body: &[ResolvedFact]) -> Option<ProofEncodingUnsupportedReason> {
    let scan = BodyAnchorScan::scan(body);
    // Proof lifting projects an element out of one container, so a read whose
    // result could have come from several has no one container to name.
    if scan
        .elements
        .values()
        .any(|containers| containers.len() > 1)
    {
        return Some(ProofEncodingUnsupportedReason::ElementFromSeveralContainers);
    }
    scan.requests
        .iter()
        .find(|(value, _)| !scan.anchored(value, &mut HashSet::default()))
        .map(|(_, reason)| reason.clone())
}

/// Checks the constraints shared by term/proof encoding. `proofs_enabled`
/// additionally checks commands that are unsupported only when recording proofs.
pub(crate) fn command_supports_proof_encoding(
    command: &ResolvedCommand,
    type_info: &TypeInfo,
    proofs_enabled: bool,
) -> Result<(), ProofEncodingUnsupportedReason> {
    // `:unsafe-seminaive` rules perform arbitrary reads against the live
    // database; the term/proof encoding can't represent that.
    if let crate::ast::GenericCommand::Rule { rule } = command
        && rule.eval_mode == crate::ast::RuleEvalMode::UnsafeSeminaive
    {
        return Err(ProofEncodingUnsupportedReason::UnsafeSeminaive);
    }
    if let crate::ast::GenericCommand::Rule { rule } = command
        && rule.eval_mode == crate::ast::RuleEvalMode::Naive
        && rule.body.iter().any(fact_has_eq_sort_primitive_result)
    {
        return Err(ProofEncodingUnsupportedReason::NaiveEqSortPrimitiveFact);
    }
    // A declared index refers to a function's columns by position. The encoding
    // rewrites that function into a view with a different shape, so the
    // declaration would silently point at the wrong columns.
    if matches!(command, crate::ast::GenericCommand::Index { .. }) {
        return Err(ProofEncodingUnsupportedReason::IndexDeclaration);
    }
    // Tuple-output functions store multiple value columns, which the term/proof encoding (built
    // around single-output constructor views) does not model.
    if let crate::ast::GenericCommand::Function { schema, .. } = command
        && schema.is_tuple_output()
    {
        return Err(ProofEncodingUnsupportedReason::TupleOutputFunction);
    }

    // A user-written `begin` block keeps its bindings local, but proof checking
    // models top-level actions one at a time, so those locals have no checkable
    // representation. The encoding's own generated blocks are unaffected: they are
    // produced after this check, and proof checking runs against the pre-encoding
    // program.
    if matches!(
        command,
        crate::ast::GenericCommand::Actions(..) | crate::ast::GenericCommand::LetBegin(..)
    ) {
        return Err(ProofEncodingUnsupportedReason::UserWrittenBeginBlock);
    }

    // The conflict check for an eq-sort output needs union-find leaders (raw id
    // equality is not e-class equality), which the encoding has no eager hook for;
    // a file using one runs plain only. Primitive/`Unit`-output `:no-merge` is
    // supported (raw equality is equality there — encoded as an FD view declared
    // native `:no-merge` + `:internal-identity-vals 1`). Constructors/relations are
    // `Constructor` commands (not `Function`), and encoded globals (`:internal-role global`,
    // produced by `remove_globals` before this check in the plain-resolve path
    // `file_supports_proofs` uses) have their own FD-view encoding — both excluded.
    if let crate::ast::GenericCommand::Function {
        merge: None,
        role: FunctionRole::Ordinary,
        schema,
        ..
    } = command
        && type_info
            .get_sort_by_name(schema.output())
            .is_some_and(|sort| sort.is_eq_sort())
    {
        return Err(ProofEncodingUnsupportedReason::NoMergeEqSortFunction);
    }

    // A `:merge` action block runs actions before its result; the proof encoding only instruments
    // the merged value, so mark it unsupported rather than emit silently-incomplete proofs.
    if let crate::ast::GenericCommand::Function {
        merge: Some(merge), ..
    } = command
        && !merge.actions.is_empty()
    {
        return Err(ProofEncodingUnsupportedReason::MergeActionBlock);
    }
    // Check all expressions for primitives without validators
    let mut primitive_without_validator = None;
    command.clone().visit_exprs(&mut |expr| {
        if let Some(name) = expr_primitive_without_validator(&expr) {
            primitive_without_validator.get_or_insert(name);
        }
        expr
    });

    if let Some(name) = primitive_without_validator {
        return Err(ProofEncodingUnsupportedReason::PrimitiveWithoutValidator(
            name,
        ));
    }

    // Check actions (not queries) for function lookups
    // Egglog supports lookups in actions at the global level, but not in proofs mode
    // Global reads are supported by the encoding.
    let mut has_function_lookup_in_action = false;
    command.clone().visit_actions(&mut |action| {
        has_function_lookup_in_action |= action_has_function_lookup(&action, type_info);
        action
    });

    if has_function_lookup_in_action {
        return Err(ProofEncodingUnsupportedReason::FunctionLookupInAction);
    }
    if let GenericCommand::Function {
        merge: Some(merge), ..
    } = command
        && type_info.expr_has_function_lookup(&merge.result).is_some()
    {
        return Err(ProofEncodingUnsupportedReason::FunctionLookupInAction);
    }

    // A value the query computes is anchored by projecting it out of a view row
    // the body reads, and a container a body primitive built is named by no such
    // row.
    if let GenericCommand::Rule { rule } = command {
        let constructed = query_built_containers(&rule.body);
        if !constructed.is_empty() {
            let mut used_in_action = false;
            for action in &rule.head.0 {
                action.clone().visit_exprs(&mut |expr| {
                    expr.walk(
                        &mut |e| {
                            if let ResolvedExpr::Var(_, v) = e
                                && constructed.contains(&v.name)
                            {
                                used_in_action = true;
                            }
                        },
                        &mut |_| {},
                    );
                    expr
                });
            }
            if used_in_action {
                return Err(ProofEncodingUnsupportedReason::ContainerCreatedInQueryUsedInAction);
            }
        }
        if let Some(reason) = body_premise_without_anchor(&rule.body) {
            return Err(reason);
        }
    }

    // Now check command-specific constraints
    match command {
        GenericCommand::Sort {
            name,
            presort_and_args: Some(_),
            ..
        } => type_info
            .get_sort_by_name(name)
            .filter(|sort| sort.is_container_sort())
            .map(|_| ())
            .ok_or(ProofEncodingUnsupportedReason::SortWithPresort),
        GenericCommand::Sort { uf: Some(_), .. } => {
            Err(ProofEncodingUnsupportedReason::SortWithUfAnnotation)
        }
        GenericCommand::UserDefined(..) => Err(ProofEncodingUnsupportedReason::UserDefinedCommand),
        GenericCommand::Output { .. } if proofs_enabled => {
            Err(ProofEncodingUnsupportedReason::OutputCommand)
        }
        // A direct nullary function root reads an existing row. Other custom
        // lookups, including the variant count, still have action semantics.
        GenericCommand::Extract(_, expr, variants) => {
            let function_root = matches!(
                expr,
                ResolvedExpr::Call(_, ResolvedCall::Func(func), args)
                    if func.subtype == crate::FunctionSubtype::Custom && args.is_empty()
            );
            if (!function_root && type_info.expr_has_function_lookup(expr).is_some())
                || type_info.expr_has_function_lookup(variants).is_some()
            {
                Err(ProofEncodingUnsupportedReason::FunctionLookupInAction)
            } else {
                Ok(())
            }
        }
        GenericCommand::Fail(_, commands) => {
            for command in commands {
                command_supports_proof_encoding(command, type_info, proofs_enabled)?;
            }
            Ok(())
        }
        ResolvedCommand::Action(ResolvedAction::Let(_, _, expr)) => {
            if expr.output_type().is_container_sort() {
                Err(ProofEncodingUnsupportedReason::LetBindingWithContainer)
            } else {
                Ok(())
            }
        }
        // After global desugar it may look like this
        ResolvedCommand::Action(ResolvedAction::Set(_span, head, _children, expr)) => {
            if matches!(head, ResolvedCall::Func(func) if func.role.is_global())
                && expr.output_type().is_container_sort()
            {
                Err(ProofEncodingUnsupportedReason::LetBindingWithContainer)
            } else {
                Ok(())
            }
        }
        _ => Ok(()),
    }
}

/// The `proof-of-min` / `proof-of-max` primitives: given two `(value, proof)`
/// pairs `(a, ap)` and `(b, bp)`, return the proof paired with the smaller /
/// larger value (same value ordering as `ordering-min`/`ordering-max`; a tie
/// takes `bp`, matching those primitives keeping `b`). Typed
/// `(T, P, T, P) -> P` for any sorts `T` and `P`, so the encoding's generated
/// `:merge` blocks can pass sort values alongside their proofs.
#[derive(Clone)]
pub(crate) struct OrientProof {
    name: String,
    take_min: bool,
}

impl OrientProof {
    pub(crate) fn min() -> Self {
        Self {
            name: "proof-of-min".into(),
            take_min: true,
        }
    }

    pub(crate) fn max() -> Self {
        Self {
            name: "proof-of-max".into(),
            take_min: false,
        }
    }
}

impl crate::Primitive for OrientProof {
    fn name(&self) -> &str {
        &self.name
    }

    fn get_type_constraints(&self, span: &Span) -> Box<dyn crate::constraint::TypeConstraint> {
        Box::new(OrientProofTypeConstraint {
            name: self.name.clone(),
            span: span.clone(),
        })
    }
}

impl crate::PurePrim for OrientProof {
    fn apply<'a, 'db>(&self, _state: crate::PureState<'a, 'db>, args: &[Value]) -> Option<Value> {
        let [a, ap, b, bp] = args else {
            return None;
        };
        let first = if self.take_min { a < b } else { a > b };
        Some(if first { *ap } else { *bp })
    }
}

struct OrientProofTypeConstraint {
    name: String,
    span: Span,
}

impl crate::constraint::TypeConstraint for OrientProofTypeConstraint {
    fn get(
        &self,
        arguments: &[crate::core::AtomTerm],
        _typeinfo: &TypeInfo,
    ) -> Vec<Box<dyn crate::constraint::Constraint<crate::core::AtomTerm, crate::ArcSort>>> {
        // `(a ap b bp) -> out`: `a`/`b` share one sort; `ap`/`bp`/`out` another.
        if arguments.len() != 5 {
            return vec![crate::constraint::impossible(
                crate::constraint::ImpossibleConstraint::ArityMismatch {
                    atom: crate::core::Atom {
                        span: self.span.clone(),
                        head: self.name.clone(),
                        args: arguments.to_vec(),
                    },
                    expected: 5,
                },
            )];
        }
        vec![
            crate::constraint::eq(arguments[2].clone(), arguments[0].clone()),
            crate::constraint::eq(arguments[3].clone(), arguments[1].clone()),
            crate::constraint::eq(arguments[4].clone(), arguments[1].clone()),
        ]
    }
}

/// The `select-eq` primitive: `(select-eq test cand if-eq else) -> if-eq` when
/// `test == cand`, else `else`. Typed `(T T P P) -> P` for any sorts `T` and `P`.
///
/// Used by a custom function's FD-view `:merge` to keep its proof column stable:
/// when the merged output equals a colliding premise's output, reuse that
/// premise's existing proof rather than mint a fresh one. Without this the proof
/// column would change on every idempotent merge (`min`/`max`/...), bumping the
/// row's timestamp and preventing saturation.
#[derive(Clone)]
pub(crate) struct SelectEqProof;

impl crate::Primitive for SelectEqProof {
    fn name(&self) -> &str {
        "select-eq"
    }

    fn get_type_constraints(&self, span: &Span) -> Box<dyn crate::constraint::TypeConstraint> {
        Box::new(SelectEqProofTypeConstraint { span: span.clone() })
    }
}

impl crate::PurePrim for SelectEqProof {
    fn apply<'a, 'db>(&self, _state: crate::PureState<'a, 'db>, args: &[Value]) -> Option<Value> {
        let [test, cand, if_eq, els] = args else {
            return None;
        };
        Some(if test == cand { *if_eq } else { *els })
    }
}

struct SelectEqProofTypeConstraint {
    span: Span,
}

impl crate::constraint::TypeConstraint for SelectEqProofTypeConstraint {
    fn get(
        &self,
        arguments: &[crate::core::AtomTerm],
        _typeinfo: &TypeInfo,
    ) -> Vec<Box<dyn crate::constraint::Constraint<crate::core::AtomTerm, crate::ArcSort>>> {
        // `(test cand if-eq else) -> out`: `test`/`cand` share one sort;
        // `if-eq`/`else`/`out` another.
        if arguments.len() != 5 {
            return vec![crate::constraint::impossible(
                crate::constraint::ImpossibleConstraint::ArityMismatch {
                    atom: crate::core::Atom {
                        span: self.span.clone(),
                        head: "select-eq".to_string(),
                        args: arguments.to_vec(),
                    },
                    expected: 5,
                },
            )];
        }
        vec![
            crate::constraint::eq(arguments[1].clone(), arguments[0].clone()),
            crate::constraint::eq(arguments[3].clone(), arguments[2].clone()),
            crate::constraint::eq(arguments[4].clone(), arguments[2].clone()),
        ]
    }
}

/// Name of the [`DropReflexiveStep`] primitive.
pub(crate) const DROP_REFLEXIVE_STEP: &str = "drop-reflexive-step";

/// The `drop-reflexive-step` primitive:
/// `(drop-reflexive-step spelling column before after) -> spelling` — the
/// packed-row spelling with `column` no longer named
/// ([`Skeleton::without_column`]) when `before == after`, and `spelling` itself
/// otherwise. Typed `(String i64 T T) -> String` for any sort `T`.
///
/// `before`/`after` must be the two values the step in `column` canonicalizes
/// between: equal values are what makes that step reflexive, and so make the
/// narrowed spelling the same composition. A column the spelling stops naming
/// is carried but never read, so the caller may fill it with anything.
#[derive(Clone, Default)]
pub(crate) struct DropReflexiveStep {
    /// `(spelling, column)` -> that spelling without the column.
    /// Math run 12 measurements (1/16 threads, with/without decomposition) saw
    /// only six insertions in 29.9–30.7 million lookups, all within the first
    /// 355 lookups. Optimize for the read-only steady state: the previous mutex
    /// contended even on cache hits.
    dropped: Arc<ReadOptimizedLock<HashMap<(Value, i64), Value>>>,
}

impl crate::Primitive for DropReflexiveStep {
    fn name(&self) -> &str {
        DROP_REFLEXIVE_STEP
    }

    fn get_type_constraints(&self, span: &Span) -> Box<dyn crate::constraint::TypeConstraint> {
        Box::new(DropReflexiveStepTypeConstraint { span: span.clone() })
    }
}

impl crate::PurePrim for DropReflexiveStep {
    fn apply<'a, 'db>(&self, state: crate::PureState<'a, 'db>, args: &[Value]) -> Option<Value> {
        let [spelling, column, before, after] = args else {
            return None;
        };
        if before != after {
            return Some(*spelling);
        }
        let base_values = crate::exec_state::Core::base_values(&state);
        let key = (*spelling, base_values.unwrap::<i64>(*column));
        if let Some(dropped) = self.dropped.read().get(&key) {
            return Some(*dropped);
        }
        let text = base_values.unwrap::<crate::sort::S>(*spelling);
        let skeleton = Skeleton::from_spelling(text.as_str())?;
        let dropped = base_values.get::<crate::sort::S>(
            skeleton
                .without_column(key.1.try_into().ok()?)?
                .spelling()
                .into(),
        );
        self.dropped.lock().insert(key, dropped);
        Some(dropped)
    }
}

struct DropReflexiveStepTypeConstraint {
    span: Span,
}

impl crate::constraint::TypeConstraint for DropReflexiveStepTypeConstraint {
    fn get(
        &self,
        arguments: &[crate::core::AtomTerm],
        typeinfo: &TypeInfo,
    ) -> Vec<Box<dyn crate::constraint::Constraint<crate::core::AtomTerm, crate::ArcSort>>> {
        // `(spelling column before after) -> out`: `spelling`/`out` are
        // `String`, `column` is `i64`, and `before`/`after` share one sort.
        if arguments.len() != 5 {
            return vec![crate::constraint::impossible(
                crate::constraint::ImpossibleConstraint::ArityMismatch {
                    atom: crate::core::Atom {
                        span: self.span.clone(),
                        head: DROP_REFLEXIVE_STEP.to_string(),
                        args: arguments.to_vec(),
                    },
                    expected: 5,
                },
            )];
        }
        let mut constraints = vec![crate::constraint::eq(
            arguments[3].clone(),
            arguments[2].clone(),
        )];
        if let Some(string) = typeinfo.get_sort_by_name("String") {
            constraints.push(crate::constraint::assign(
                arguments[0].clone(),
                string.clone(),
            ));
            constraints.push(crate::constraint::assign(
                arguments[4].clone(),
                string.clone(),
            ));
        }
        if let Some(int) = typeinfo.get_sort_by_name("i64") {
            constraints.push(crate::constraint::assign(arguments[1].clone(), int.clone()));
        }
        constraints
    }
}

/// Every expression node of a rule body, in a canonical pre-order: the facts in
/// written order, each `Eq` fact's two sides left to right, and each call's
/// arguments after the call itself.
///
/// Raw primitive projections identify their source call by this index.
pub(crate) fn body_exprs(body: &[ResolvedFact]) -> Vec<&ResolvedExpr> {
    fn walk<'a>(expr: &'a ResolvedExpr, out: &mut Vec<&'a ResolvedExpr>) {
        out.push(expr);
        if let ResolvedExpr::Call(_, head, args) = expr
            && !matches!(head, ResolvedCall::Func(func) if func.role.is_global())
        {
            for arg in args {
                walk(arg, out);
            }
        }
    }
    let mut out = vec![];
    for fact in body {
        match fact {
            ResolvedFact::Fact(expr) => walk(expr, &mut out),
            ResolvedFact::Eq(_, lhs, rhs) => {
                walk(lhs, &mut out);
                walk(rhs, &mut out);
            }
        }
    }
    out
}

/// The index `expr` has in [`body_exprs`], by node identity.
pub(crate) fn body_expr_index(body: &[ResolvedFact], expr: &ResolvedExpr) -> Option<usize> {
    body_exprs(body)
        .into_iter()
        .position(|candidate| std::ptr::eq(candidate, expr))
}

/// A term a top-level action names, for the fiats that say a term exists.
#[derive(Clone, Copy)]
pub(crate) enum ActionNode<'a> {
    /// A node written in the action.
    Expr(&'a ResolvedExpr),
    /// The row a `set` writes, `f(args…, value)`. The encoding proves that term
    /// exists, but no expression of the action denotes it.
    Row(&'a ResolvedAction),
}

/// Every term a top-level action names, in a canonical order: the action's
/// expressions in written order with each call's arguments after the call, then
/// the row a `set` writes.
///
/// A fiat identifies its source term by this index. Global reads remain one source node;
/// their storage keys introduced by global lowering are not source expressions.
pub(crate) fn action_nodes(action: &ResolvedAction) -> Vec<ActionNode<'_>> {
    let mut out = vec![];
    visit_action_nodes(action, &mut |node, _| out.push(node));
    out
}

pub(crate) fn visit_action_nodes<'a>(
    action: &'a ResolvedAction,
    visit: &mut impl FnMut(ActionNode<'a>, &[usize]),
) {
    fn walk<'a>(
        expr: &'a ResolvedExpr,
        path: &mut Vec<usize>,
        visit: &mut impl FnMut(ActionNode<'a>, &[usize]),
    ) {
        visit(ActionNode::Expr(expr), path);
        if let ResolvedExpr::Call(_, head, args) = expr
            && !matches!(head, ResolvedCall::Func(func) if func.role.is_global())
        {
            for (i, arg) in args.iter().enumerate() {
                path.push(i);
                walk(arg, path, visit);
                path.pop();
            }
        }
    }
    let mut operand = |i, expr| walk(expr, &mut vec![i], visit);
    match action {
        ResolvedAction::Let(_, _, expr) | ResolvedAction::Expr(_, expr) => operand(0, expr),
        ResolvedAction::Set(_, head, args, value) => {
            if !matches!(head, ResolvedCall::Func(func) if func.role.is_global()) {
                for (i, arg) in args.iter().enumerate() {
                    operand(i, arg);
                }
            }
            operand(args.len(), value);
            visit(ActionNode::Row(action), &[]);
        }
        ResolvedAction::Change(_, _, _, args) => {
            for (i, arg) in args.iter().enumerate() {
                operand(i, arg);
            }
        }
        ResolvedAction::Union(_, lhs, rhs) => {
            operand(0, lhs);
            operand(1, rhs);
        }
        ResolvedAction::Panic(..) => {}
    }
}
