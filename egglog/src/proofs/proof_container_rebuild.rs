//! Runtime traversal of container values and their recorded equality reads.

use crate::exec_state::{Internal, RegistrySealed};
use crate::sort::VecContainer;
use crate::*;

/// Name of an eq-sort's `uf_canon` primitive, derived from its `@UF_<S>` table
/// name. The encoder and the typechecker compute it the same way, so the
/// desugared program needs no extra annotation to find it.
pub(crate) fn uf_canon_prim_name(uf_name: &str) -> String {
    format!("{uf_name}_canon")
}

/// Register an eq-sort's single-term canonicalization primitive, so a rebuild
/// rule can canonicalize a term in its action:
/// `uf_canon : (S S) -> S` — `(term fallback)`, the term's `@UF_<S>` leader, or
/// `fallback` when it has no row. Callers pass the term itself, making it
/// leader-or-self.
///
/// It reads `@UF_<S>`, so it is sound only in the action of a rule whose body
/// joins the driving `@UF` delta. Called from the sort's Sort command, so it
/// exists both during encoding and on re-parse.
pub(crate) fn register_uf_canon(eg: &mut EGraph, sort_name: &str, uf_name: &str) {
    let Some(sort) = eg.get_sort_by_name(sort_name).cloned() else {
        return;
    };
    let table = uf_name.to_string();
    eg.add_internal_primitive(
        UfCanonCol {
            name: uf_canon_prim_name(uf_name),
            key_sort: sort.clone(),
            out_sort: sort,
        },
        WriteState::valid_contexts(),
        move |egraph, _| egraph.register_view_column_read(table.clone(), 1, 0),
    );
}

/// One column of an eq-sort's `@UF_<S>` row, read by term with a fallback (see
/// [`register_uf_canon`]).
#[derive(Clone)]
struct UfCanonCol {
    name: String,
    key_sort: ArcSort,
    out_sort: ArcSort,
}

impl Primitive for UfCanonCol {
    fn name(&self) -> &str {
        &self.name
    }

    fn get_type_constraints(&self, span: &Span) -> Box<dyn TypeConstraint> {
        // (term fallback) -> column
        SimpleTypeConstraint::new(
            &self.name,
            vec![
                self.key_sort.clone(),
                self.out_sort.clone(),
                self.out_sort.clone(),
            ],
            span.clone(),
        )
        .into_box()
    }
}

/// Register a container sort's rebuild primitives from its
/// [`ContainerRebuildSpec`]. Called when a container Sort command carrying an
/// `:internal-container-rebuild` annotation is typechecked, so the primitives
/// exist before the rebuild rules — both during encoding and on re-parse.
pub(crate) fn register_container_rebuild_from_spec(
    eg: &mut EGraph,
    sort_name: &str,
    spec: &ContainerRebuildSpec,
) {
    let Some(container_sort) = eg.get_sort_by_name(sort_name).cloned() else {
        return;
    };
    // Each element eq-sort's single UF table, recovered from proof_state (filled
    // by the element sorts' `:internal-uf` on re-parse) rather than the spec.
    let mut uf_names = HashMap::default();
    collect_element_uf_names(eg, &container_sort, &mut uf_names);

    eg.add_read_primitive(
        ContainerRebuild {
            name: spec.internal_rebuild_prim.clone(),
            container_sort: container_sort.clone(),
            uf_names: uf_names.clone(),
        },
        None,
    );

    if let Some((name, output)) = spec.internal_read_trace.as_deref() {
        let output = eg
            .get_sort_by_name(output)
            .expect("the provenance pass declares its trace sort")
            .clone();
        eg.add_read_primitive(
            ContainerReadTrace {
                name: name.clone(),
                input: container_sort,
                output,
                tables: uf_names,
            },
            None,
        );
    }
}

/// Each transitively-reachable eq-sort element's single UF table, from
/// `proof_state.uf_parent` (filled by element sorts' `:internal-uf`).
fn collect_element_uf_names(eg: &EGraph, sort: &ArcSort, out: &mut HashMap<String, String>) {
    for elem in sort.inner_sorts() {
        if elem.is_eq_sort() {
            if let Some(uf) = eg.proof_state.uf_parent.get(elem.name()) {
                out.insert(elem.name().to_string(), uf.clone());
            }
        } else if elem.is_eq_container_sort() {
            collect_element_uf_names(eg, &elem, out);
        }
    }
}

/// Re-intern container `value` of `sort` with each contained value remapped
/// through `leaders` (an old-value -> union-find-leader map); the value-level
/// half of the container rebuild performed by the rebuild rules.
pub(crate) fn rebuild_with_leaders(
    cvs: &ContainerValues,
    es: &mut ExecutionState,
    sort: &ArcSort,
    value: Value,
    leaders: &HashMap<Value, Value>,
) -> Value {
    let type_id = sort
        .value_type()
        .expect("container sorts have a value type");
    cvs.rebuild_val_with(type_id, value, es, &|v| {
        leaders.get(&v).copied().unwrap_or(v)
    })
    // The sort said this value is a container of that type.
    .unwrap_or(value)
}

/// Recursively canonicalize a container `value` of sort `sort` for the term
/// encoding, returning the rebuilt interned value. Each element is resolved by
/// a uniform per-child rule: an eq-sort element maps to its union-find leader
/// (via the single `UF_<E>` row), a
/// container element is recursively rebuilt, and anything else is unchanged.
pub(super) fn rebuild_container_value_rec(
    state: &mut ReadState,
    sort: &ArcSort,
    value: Value,
    uf_names: &HashMap<String, String>,
) -> Option<Value> {
    let elements = {
        let cvs = state.container_values();
        sort.inner_values(cvs, value)
    };
    let mut leaders: HashMap<Value, Value> = HashMap::default();
    for (esort, eval) in &elements {
        let new = if esort.is_eq_sort() {
            lookup_uf_row(state, uf_names, esort, *eval, false)
                .map(|(leader, _)| leader)
                .unwrap_or(*eval)
        } else if esort.is_eq_container_sort() {
            rebuild_container_value_rec(state, esort, *eval, uf_names)?
        } else {
            *eval
        };
        if new != *eval {
            leaders.insert(*eval, new);
        }
    }
    let cvs = state.container_values();
    let es = state.raw_exec_state();
    Some(rebuild_with_leaders(cvs, es, sort, value, &leaders))
}

/// Look up an eq-sort element's single-UF row. The first value column is the
/// leader; proof mode also returns the row's evidence.
/// A missing row means the element is already a root.
fn lookup_uf_row<'a, 'db: 'a, S>(
    state: &S,
    uf_names: &HashMap<String, String>,
    esort: &ArcSort,
    eval: Value,
    proof_mode: bool,
) -> Option<(Value, Option<(Value, Value)>)>
where
    S: RegistrySealed<'a, 'db>,
{
    let uf_name = uf_names.get(esort.name())?;
    let action = state.registry().lookup_table(uf_name)?;
    let values = action.lookup_values(state.es(), &[eval])?;
    Some((values[0], proof_mode.then(|| (values[1], values[2]))))
}

/// A term-encoding primitive that canonicalizes a container value's elements to
/// their union-find leaders (recursing through nested containers). Registered
/// per container sort by `container_rebuild_prim` and
/// invoked from the container-column arm of the rebuild rules. It reads the
/// single `UF_<E>` tables, so it is only valid in a `:naive` rule (read-context body).
#[derive(Clone)]
struct ContainerRebuild {
    name: String,
    container_sort: ArcSort,
    /// element-sort name -> single `UF_<E>` table name (all reachable eq-sorts)
    uf_names: HashMap<String, String>,
}

impl Primitive for ContainerRebuild {
    fn name(&self) -> &str {
        &self.name
    }

    fn get_type_constraints(&self, span: &Span) -> Box<dyn TypeConstraint> {
        SimpleTypeConstraint::new(
            &self.name,
            vec![self.container_sort.clone(), self.container_sort.clone()],
            span.clone(),
        )
        .into_box()
    }
}

impl ReadPrim for ContainerRebuild {
    fn apply<'a, 'db>(&self, mut state: ReadState<'a, 'db>, args: &[Value]) -> Option<Value> {
        rebuild_container_value_rec(&mut state, &self.container_sort, args[0], &self.uf_names)
    }
}

/// Dependencies read by a container traversal: each row's firing ID followed by
/// its write index. Interpreting those rows as equalities belongs to the
/// congruence lifter.
#[derive(Clone)]
struct ContainerReadTrace {
    name: String,
    input: ArcSort,
    output: ArcSort,
    tables: HashMap<String, String>,
}

impl Primitive for ContainerReadTrace {
    fn name(&self) -> &str {
        &self.name
    }
    fn get_type_constraints(&self, span: &Span) -> Box<dyn TypeConstraint> {
        SimpleTypeConstraint::new(
            &self.name,
            vec![self.input.clone(), self.output.clone()],
            span.clone(),
        )
        .into_box()
    }
}

impl ReadPrim for ContainerReadTrace {
    fn apply<'a, 'db>(&self, mut state: ReadState<'a, 'db>, args: &[Value]) -> Option<Value> {
        fn collect(
            state: &ReadState<'_, '_>,
            tables: &HashMap<String, String>,
            sort: &ArcSort,
            value: Value,
            seen: &mut HashSet<Value>,
            reads: &mut Vec<Value>,
        ) {
            for (element_sort, element) in sort.inner_values(state.container_values(), value) {
                if element_sort.is_eq_sort() {
                    if seen.insert(element)
                        && let Some((leader, Some((firing, index)))) =
                            lookup_uf_row(state, tables, &element_sort, element, true)
                        && leader != element
                    {
                        reads.extend([firing, index]);
                    }
                } else if element_sort.is_eq_container_sort() {
                    collect(state, tables, &element_sort, element, seen, reads);
                }
            }
        }
        let mut data = Vec::new();
        collect(
            &state,
            &self.tables,
            &self.input,
            args[0],
            &mut HashSet::default(),
            &mut data,
        );
        Some(state.register_container(VecContainer {
            do_rebuild: false,
            data,
        }))
    }
}
