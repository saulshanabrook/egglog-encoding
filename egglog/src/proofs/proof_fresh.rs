//! Runtime primitives for views and append-only provenance records.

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

/// Name of the primitive reading the firing that wrote a view's row. The
/// prefix survives name sanitization, and the embedded view name is rewritten
/// as its declaration is when a lowered program is replayed.
pub(crate) fn view_proof_prim_name(view_name: &str) -> String {
    format!("view-proof-{view_name}")
}

/// Name of the primitive returning the e-class of a view's row, adding the row
/// if it is missing. See [`view_proof_prim_name`].
pub(crate) fn intern_prim_name(view_name: &str) -> String {
    format!("intern-{view_name}!")
}

/// Name of the primitive reading a view's source value. See
/// [`view_proof_prim_name`].
pub(crate) fn view_root_prim_name(view_name: &str) -> String {
    format!("view-root-{view_name}")
}

/// Name of the primitive reading which write of its firing a view's row is.
/// See [`view_proof_prim_name`].
pub(crate) fn view_index_prim_name(view_name: &str) -> String {
    format!("view-index-{view_name}")
}

/// Name of the primitive recording a firing in `relation` if an interner
/// kept its ID. See [`view_proof_prim_name`].
pub(crate) fn selected_row_prim_name(relation: &str) -> String {
    format!("record-if-selected-{relation}!")
}

/// Register a firing relation's [`selected_row_prim_name`] primitive.
/// `arg_sorts` is the relation's input columns up to the firing's ID, whose
/// sort is `id_sort`.
pub(crate) fn register_selected_row(
    eg: &mut EGraph,
    relation: &str,
    arg_sorts: Vec<ArcSort>,
    id_sort: ArcSort,
) {
    let n_args = arg_sorts.len();
    let selected = SelectedRow {
        name: selected_row_prim_name(relation),
        arg_sorts: [id_sort.clone(), id_sort.clone()]
            .into_iter()
            .chain(arg_sorts)
            .collect(),
        id_sort,
    };
    let name = relation.to_owned();
    eg.add_internal_primitive(selected, WriteState::valid_contexts(), move |egraph, _| {
        // A firing relation's one value column is `Unit`.
        let unit = egraph.base_values().get(());
        egraph.register_selected_row(name.clone(), n_args, vec![unit])
    });
}

/// `record-if-selected-<Relation>!`: `(candidate selected args…) -> selected`.
/// Asserts the row `(relation args… candidate)` when `candidate` is the ID an
/// interner selected.
#[derive(Clone)]
struct SelectedRow {
    name: String,
    arg_sorts: Vec<ArcSort>,
    id_sort: ArcSort,
}

impl Primitive for SelectedRow {
    fn name(&self) -> &str {
        &self.name
    }
    fn get_type_constraints(&self, span: &Span) -> Box<dyn TypeConstraint> {
        let mut sig = self.arg_sorts.clone();
        sig.push(self.id_sort.clone());
        SimpleTypeConstraint::new(&self.name, sig, span.clone()).into_box()
    }

    fn infer_action_output(&self, _args: &[core::AtomTerm], _types: &TypeInfo) -> Option<ArcSort> {
        Some(self.id_sort.clone())
    }
}

/// Register the interner and optional evidence reader for a view.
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
            name: intern_prim_name(view_name),
            key_sorts: key_sorts.clone(),
            out_sorts: out_sorts.clone(),
        };
        let name = view_name.to_string();
        eg.add_internal_primitive(intern, WriteState::valid_contexts(), move |egraph, _| {
            egraph.register_view_intern(name.clone(), n_keys, out_arity)
        });
    }

    // Evidence columns follow the source value; the backend reads each as an
    // ordinary column.
    let readers = [
        view_proof_prim_name(view_name),
        view_index_prim_name(view_name),
    ];
    for (column, reader) in (1..out_sorts.len()).zip(readers) {
        let view_proof = ViewProof {
            name: reader,
            key_sorts: key_sorts.clone(),
            proof_sort: out_sorts[column].clone(),
        };
        let name = view_name.to_string();
        eg.add_internal_primitive(
            view_proof,
            WriteState::valid_contexts(),
            move |egraph, _| egraph.register_view_column_read(name.clone(), n_keys, column),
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

/// Reads one evidence column of a view's row by its key.
///
/// Signature `(keys… fallback) -> evidence`: the column of the row with these
/// keys, or `fallback` when the view has no such row.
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
