//! Runtime primitives for views and append-only provenance records.

use crate::constraint::{Constraint, ImpossibleConstraint, assign, eq, impossible};
use crate::exec_state::{Internal, RegistrySealed};
use crate::*;

/// Read the source output of a custom-function view without creating it.
/// Registered with the view so the same read is available in encoded replay.
#[derive(Clone)]
struct ExtractFunctionRoot {
    name: String,
    function: Arc<FuncType>,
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

/// Register the primitives a table's declaration names. A primitive the
/// table's columns cannot support is not registered.
pub(crate) fn register_table_primitives(eg: &mut EGraph, decl: &ResolvedFunctionDecl) {
    let primitives = &decl.primitives;
    if primitives.is_empty() {
        return;
    }
    let Some(function) = eg.type_info.get_func_type(&decl.name).cloned() else {
        return;
    };
    let key_sorts = &function.input;
    let out_sorts = &function.outputs;
    let n_keys = key_sorts.len();
    if let Some(name) = &primitives.intern
        && out_sorts[0].is_eq_sort()
    {
        let intern = Intern {
            name: name.clone(),
            key_sorts: key_sorts.clone(),
            out_sorts: out_sorts.clone(),
        };
        let (table, out_arity) = (decl.name.clone(), out_sorts.len());
        eg.add_internal_primitive(intern, WriteState::valid_contexts(), move |egraph, _| {
            egraph.register_view_intern(table.clone(), n_keys, out_arity)
        });
    }
    if let Some(name) = &primitives.root {
        let mut source = function.as_ref().clone();
        source.outputs.truncate(1);
        let reader = ExtractFunctionRoot {
            name: name.clone(),
            function: Arc::new(source),
        };
        if decl.role.is_global() {
            eg.add_write_primitive(reader, None);
        } else {
            eg.add_read_primitive(reader, None);
        }
    }
    let canon = primitives.canon.iter().map(|name| (0, name));
    let evidence = primitives.evidence.iter();
    let evidence = evidence.flat_map(|(firing, write)| [(1, firing), (2, write)]);
    let columns = canon.chain(evidence);
    for (column, name) in columns.filter(|(column, _)| *column < out_sorts.len()) {
        let reader = ColumnRead {
            name: name.clone(),
            key_sorts: key_sorts.clone(),
            column_sort: out_sorts[column].clone(),
        };
        let table = decl.name.clone();
        eg.add_internal_primitive(reader, WriteState::valid_contexts(), move |egraph, _| {
            egraph.register_view_column_read(table.clone(), n_keys, column)
        });
    }
    if let Some(name) = &primitives.record
        && let Some((id_sort, arg_sorts)) = key_sorts.split_last()
        && id_sort.is_eq_sort()
        && matches!(out_sorts.as_slice(), [out] if out.name() == "Unit")
    {
        let n_args = arg_sorts.len();
        let record = SelectedRow {
            name: name.clone(),
            arg_sorts: [id_sort.clone(), id_sort.clone()]
                .into_iter()
                .chain(arg_sorts.iter().cloned())
                .collect(),
            id_sort: id_sort.clone(),
        };
        let table = decl.name.clone();
        eg.add_internal_primitive(record, WriteState::valid_contexts(), move |egraph, _| {
            let unit = egraph.base_values().get(());
            egraph.register_selected_row(table.clone(), n_args, vec![unit])
        });
    }
}

/// A table's `record` primitive: `(candidate selected args…) -> selected`.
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

/// A table's `intern` primitive: return the existing e-class, or mint it and insert the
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

/// A table's `canon` and `evidence` primitives: each reads one output column
/// of a row by its key.
///
/// Signature `(keys… fallback) -> column`: the column of the row with these
/// keys, or `fallback` when the table has no such row.
#[derive(Clone)]
struct ColumnRead {
    name: String,
    key_sorts: Vec<ArcSort>,
    column_sort: ArcSort,
}

impl Primitive for ColumnRead {
    fn name(&self) -> &str {
        &self.name
    }
    fn get_type_constraints(&self, span: &Span) -> Box<dyn TypeConstraint> {
        // (keys… fallback) -> column
        let mut sig = self.key_sorts.clone();
        sig.push(self.column_sort.clone());
        sig.push(self.column_sort.clone());
        SimpleTypeConstraint::new(&self.name, sig, span.clone()).into_box()
    }

    fn infer_action_output(&self, _args: &[core::AtomTerm], _types: &TypeInfo) -> Option<ArcSort> {
        Some(self.column_sort.clone())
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

/// The `select-eq` primitive: `(select-eq test cand if-eq else) -> if-eq` when
/// `test == cand`, else `else`. Typed `(T T P P) -> P` for any sorts `T` and `P`.
///
/// A recorded merge uses it to keep the evidence of a colliding row when the
/// merged output equals that row's, so that merging a row with an equal one
/// leaves the table unchanged and the program can saturate.
#[derive(Clone)]
pub(crate) struct SelectEqProof;

impl Primitive for SelectEqProof {
    fn name(&self) -> &str {
        "select-eq"
    }

    fn get_type_constraints(&self, span: &Span) -> Box<dyn TypeConstraint> {
        Box::new(SelectEqProofTypeConstraint { span: span.clone() })
    }
}

impl PurePrim for SelectEqProof {
    fn apply<'a, 'db>(&self, _state: PureState<'a, 'db>, args: &[Value]) -> Option<Value> {
        let [test, cand, if_eq, els] = args else {
            return None;
        };
        Some(if test == cand { *if_eq } else { *els })
    }
}

struct SelectEqProofTypeConstraint {
    span: Span,
}

impl TypeConstraint for SelectEqProofTypeConstraint {
    fn get(
        &self,
        arguments: &[core::AtomTerm],
        _typeinfo: &TypeInfo,
    ) -> Vec<Box<dyn Constraint<core::AtomTerm, ArcSort>>> {
        // `(test cand if-eq else) -> out`: `test`/`cand` share one sort;
        // `if-eq`/`else`/`out` another.
        if arguments.len() != 5 {
            return vec![impossible(ImpossibleConstraint::ArityMismatch {
                atom: core::Atom {
                    span: self.span.clone(),
                    head: "select-eq".to_string(),
                    args: arguments.to_vec(),
                },
                expected: 5,
            })];
        }
        vec![
            eq(arguments[1].clone(), arguments[0].clone()),
            eq(arguments[3].clone(), arguments[2].clone()),
            eq(arguments[4].clone(), arguments[2].clone()),
        ]
    }
}
