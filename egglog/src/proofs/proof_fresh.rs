//! Runtime primitives for FD views and append-only provenance records.

use crate::constraint::{assign, impossible};
use crate::exec_state::{Internal, RegistrySealed};
use crate::*;

/// Read the source output of a custom-function view without creating it.
/// Registered with the view so the same read is available in encoded replay.
#[derive(Clone)]
pub(crate) struct ExtractFunctionRoot {
    pub(crate) name: String,
    pub(crate) function: Arc<FuncType>,
}

impl Primitive for ExtractFunctionRoot {
    fn name(&self) -> &str {
        &self.name
    }

    fn get_type_constraints(&self, span: &Span) -> Box<dyn TypeConstraint> {
        let mut signature = self.function.input.clone();
        signature.push(self.function.output().clone());
        SimpleTypeConstraint::new(&self.name, signature, span.clone()).into_box()
    }

    fn infer_action_output(&self, _args: &[core::AtomTerm], _types: &TypeInfo) -> Option<ArcSort> {
        Some(self.function.output().clone())
    }
}

impl ReadPrim for ExtractFunctionRoot {
    fn apply<'a, 'db>(&self, mut state: ReadState<'a, 'db>, args: &[Value]) -> Option<Value> {
        Internal::apply_resolved_function(&mut state, &self.function, args)
    }
}

// Global bindings are immutable during a rule firing and may be read by merges.
impl WritePrim for ExtractFunctionRoot {
    fn apply<'a, 'db>(&self, state: WriteState<'a, 'db>, args: &[Value]) -> Option<Value> {
        debug_assert!(self.function.role.is_global());
        let table = state.registry().lookup_table(&self.function.name)?;
        table
            .is_live(state.es())
            .then(|| table.lookup(state.es(), args))
            .flatten()
    }
}

/// Deterministic name of an FD view's proof-column read primitive. Stable
/// prefixes survive name sanitization, while embedded view names are rewritten
/// identically to their declarations when encoded programs are replayed.
pub(crate) fn view_proof_prim_name(view_name: &str) -> String {
    format!("view-proof-{view_name}")
}

/// Deterministic name of a proof-node relation's mint primitive. See
/// [`view_proof_prim_name`] for why the prefix carries no internal marker.
pub(crate) fn mint_prim_name(relation: &str) -> String {
    format!("mint-{relation}!")
}

pub(crate) fn retained_mint_prim_name(relation: &str) -> String {
    format!("retain-or-mint-{relation}!")
}

pub(crate) fn selected_row_prim_name(relation: &str) -> String {
    format!("record-if-selected-{relation}!")
}

/// Register a proof-node relation's mint primitive. `arg_sorts` is the
/// relation's input columns up to the minted id, whose sort is `id_sort`. The
/// runtime entrypoint writes the e-graph's storage.
pub(crate) fn register_mint(
    eg: &mut EGraph,
    relation: &str,
    arg_sorts: Vec<ArcSort>,
    id_sort: ArcSort,
) {
    let n_args = arg_sorts.len();
    let mint = MintRow {
        name: mint_prim_name(relation),
        arg_sorts: arg_sorts.clone(),
        id_sort: id_sort.clone(),
    };
    let name = relation.to_string();
    eg.add_internal_primitive(mint, WriteState::valid_contexts(), move |egraph, _| {
        // A proof-node relation's one value column is `Unit`: the row says only
        // that the node exists.
        let unit = egraph.base_values().get(());
        egraph.register_mint_row(name.clone(), n_args, vec![unit])
    });
    let retained = MintRow {
        name: retained_mint_prim_name(relation),
        arg_sorts: [id_sort.clone(), id_sort.clone()]
            .into_iter()
            .chain(arg_sorts)
            .collect(),
        id_sort,
    };
    let mut selected = retained.clone();
    selected.name = selected_row_prim_name(relation);
    let name = relation.to_owned();
    eg.add_internal_primitive(selected, WriteState::valid_contexts(), move |egraph, _| {
        let unit = egraph.base_values().get(());
        egraph.register_selected_row(name.clone(), n_args, vec![unit])
    });
    let name = relation.to_owned();
    eg.add_internal_primitive(retained, WriteState::valid_contexts(), move |egraph, _| {
        let unit = egraph.base_values().get(());
        egraph.register_retained_mint_row(name.clone(), n_args, vec![unit])
    });
}

/// `mint-<Relation>!`: mint a fresh id of the relation's id column and assert
/// the row `(relation args… fresh)`. Impure — every call mints a new id, so the
/// row is always new.
#[derive(Clone)]
struct MintRow {
    name: String,
    arg_sorts: Vec<ArcSort>,
    id_sort: ArcSort,
}

impl Primitive for MintRow {
    fn name(&self) -> &str {
        &self.name
    }
    fn get_type_constraints(&self, span: &Span) -> Box<dyn TypeConstraint> {
        // (args…) -> id
        let mut sig = self.arg_sorts.clone();
        sig.push(self.id_sort.clone());
        SimpleTypeConstraint::new(&self.name, sig, span.clone()).into_box()
    }

    fn infer_action_output(&self, _args: &[core::AtomTerm], _types: &TypeInfo) -> Option<ArcSort> {
        Some(self.id_sort.clone())
    }
}

/// Register the interner and optional evidence reader for an FD view.
/// The first output is the source value; a second output holds its evidence.
pub(crate) fn register_view_primitives(
    eg: &mut EGraph,
    view_name: &str,
    key_sorts: Vec<ArcSort>,
    out_sorts: Vec<ArcSort>,
) {
    let n_keys = key_sorts.len();
    let out_arity = out_sorts.len();
    if out_sorts[0].is_eq_sort() {
        let intern = Intern {
            name: format!("intern-{view_name}!"),
            key_sorts: key_sorts.clone(),
            out_sorts: out_sorts.clone(),
        };
        let name = view_name.to_string();
        eg.add_internal_primitive(intern, WriteState::valid_contexts(), move |egraph, _| {
            egraph.register_view_intern(name.clone(), n_keys, out_arity)
        });
    }

    // The proof column reader is only meaningful in proof mode (2-output view).
    if out_sorts.len() >= 2 {
        let view_proof = ViewProof {
            name: view_proof_prim_name(view_name),
            key_sorts,
            proof_sort: out_sorts[1].clone(),
        };
        let name = view_name.to_string();
        eg.add_internal_primitive(
            view_proof,
            WriteState::valid_contexts(),
            // Evidence is output column 1; the backend reads an ordinary column.
            move |egraph, _| egraph.register_view_column_read(name.clone(), n_keys, 1),
        );
    }
}

/// `intern-<View>!`: return the existing e-class, or mint it and insert the
/// supplied remaining outputs when the key is absent.
#[derive(Clone)]
struct Intern {
    name: String,
    key_sorts: Vec<ArcSort>,
    out_sorts: Vec<ArcSort>,
}

impl Primitive for Intern {
    fn name(&self) -> &str {
        &self.name
    }
    fn get_type_constraints(&self, span: &Span) -> Box<dyn TypeConstraint> {
        // (keys… remaining_outputs…) -> eclass
        let mut sig = self.key_sorts.clone();
        sig.extend(self.out_sorts[1..].iter().cloned());
        sig.push(self.out_sorts[0].clone());
        SimpleTypeConstraint::new(&self.name, sig, span.clone()).into_box()
    }

    fn infer_action_output(&self, _args: &[core::AtomTerm], _types: &TypeInfo) -> Option<ArcSort> {
        Some(self.out_sorts[0].clone())
    }
}

/// Reads an FD view's proof column (column 1) by its key, for building the
/// `fresh = canonical` connector proof after interning.
///
/// Signature `(keys… fallback) -> proof`: returns the committed view proof for
/// the key, or `fallback` when the key is absent. The fallback lets the caller
/// build `Trans(own, Sym(view_proof))` uniformly — when the view was just seeded
/// (empty at read time) the caller passes its own conclusion, so the connector
/// collapses to a reflexive `fresh = fresh`.
#[derive(Clone)]
struct ViewProof {
    name: String,
    key_sorts: Vec<ArcSort>,
    proof_sort: ArcSort,
}

impl Primitive for ViewProof {
    fn name(&self) -> &str {
        &self.name
    }
    fn get_type_constraints(&self, span: &Span) -> Box<dyn TypeConstraint> {
        // (keys… fallback_proof) -> proof
        let mut sig = self.key_sorts.clone();
        sig.push(self.proof_sort.clone());
        sig.push(self.proof_sort.clone());
        SimpleTypeConstraint::new(&self.name, sig, span.clone()).into_box()
    }

    fn infer_action_output(&self, _args: &[core::AtomTerm], _types: &TypeInfo) -> Option<ArcSort> {
        Some(self.proof_sort.clone())
    }
}

/// Name of the single generic mint primitive. It takes the target sort as a
/// string literal — `(get-fresh! "Math")` — so one primitive serves every
/// eq-sort and the desugared program references a stable, always-registered name
/// (rather than a per-sort `@`-name a name-sanitizer would mangle on re-parse).
pub(crate) const GET_FRESH_PRIM_NAME: &str = "get-fresh!";

/// Register the generic `get-fresh!` primitive, minting from the e-graph's id
/// counter. It is available both during encoding and when the desugared program
/// is re-parsed.
pub(crate) fn register_get_fresh(eg: &mut EGraph) {
    eg.add_internal_primitive(GetFresh, WriteState::valid_contexts(), |egraph, _| {
        egraph.register_fresh_id()
    });
}

/// `get-fresh! "Sort" -> Sort`: mint a fresh id of the named eq-sort from the
/// shared id counter. Impure — every call returns a new id. The leading
/// string names the output sort (its runtime ignores the arg and just mints); the
/// mint itself uses the e-graph's shared id counter.
#[derive(Clone)]
struct GetFresh;

impl Primitive for GetFresh {
    fn name(&self) -> &str {
        GET_FRESH_PRIM_NAME
    }
    fn get_type_constraints(&self, span: &Span) -> Box<dyn TypeConstraint> {
        Box::new(GetFreshTypeConstraint { span: span.clone() })
    }

    fn infer_action_output(&self, args: &[core::AtomTerm], types: &TypeInfo) -> Option<ArcSort> {
        let [core::AtomTerm::Literal(_, Literal::String(name))] = args else {
            return None;
        };
        types.get_sort_by_name(name).cloned()
    }
}

/// `(get-fresh! "Sort") -> Sort`: the leading string literal names the output
/// eq-sort; the output is constrained to that sort.
struct GetFreshTypeConstraint {
    span: Span,
}

impl TypeConstraint for GetFreshTypeConstraint {
    fn check_signature(&self, sorts: &[ArcSort], typeinfo: &TypeInfo) -> Option<bool> {
        // Resolution uses placeholder arguments rather than a sort-name string,
        // so `get` only constrains the first argument in this case.
        Some(
            sorts.len() == 2
                && typeinfo
                    .get_sort_by_name("String")
                    .is_none_or(|s| s.name() == sorts[0].name()),
        )
    }

    fn get(
        &self,
        arguments: &[crate::core::AtomTerm],
        typeinfo: &TypeInfo,
    ) -> Vec<Box<dyn crate::constraint::Constraint<crate::core::AtomTerm, ArcSort>>> {
        // `("Sort") -> out`: two signature entries (the string arg and the output).
        let [arg, out] = arguments else {
            return vec![impossible(
                crate::constraint::ImpossibleConstraint::ArityMismatch {
                    atom: crate::core::Atom {
                        span: self.span.clone(),
                        head: GET_FRESH_PRIM_NAME.to_string(),
                        args: arguments.to_vec(),
                    },
                    expected: 2,
                },
            )];
        };
        let string_sort = typeinfo.get_sort_by_name("String");
        // At real type-checking time the first arg is the sort-name string literal;
        // resolve the output eq-sort from it. At `accept`/resolution time the
        // constraint is run over placeholder literals (no real string), so fall
        // back to only requiring the first arg to be a `String` — the output sort
        // then comes from the already-resolved types.
        if let crate::core::AtomTerm::Literal(_, crate::ast::Literal::String(sort_name)) = arg
            && let Some(out_sort) = typeinfo.get_sort_by_name(sort_name)
        {
            let mut cs = vec![assign(out.clone(), out_sort.clone())];
            if let Some(ss) = string_sort {
                cs.push(assign(arg.clone(), ss.clone()));
            }
            return cs;
        }
        match string_sort {
            Some(ss) => vec![assign(arg.clone(), ss.clone())],
            None => vec![],
        }
    }
}
