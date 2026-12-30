//! Runtime traversal of container values and their recorded equality reads.

use crate::exec_state::{Internal, RegistrySealed};
use crate::sort::{PairContainer, VecContainer};
use crate::*;

/// Register the primitives a container sort's declaration names.
pub(crate) fn register_container_primitives(
    eg: &mut EGraph,
    sort_name: &str,
    primitives: &ContainerPrimitives,
) {
    let Some(container_sort) = eg.get_sort_by_name(sort_name).cloned() else {
        return;
    };
    // Each element eq-sort's single UF table, recovered from proof_state (filled
    // by the element sorts' `:internal-uf` on re-parse).
    let mut uf_names = HashMap::default();
    collect_element_uf_names(eg, &container_sort, &mut uf_names);

    eg.add_read_primitive(
        ContainerRebuild {
            name: primitives.rebuild.clone(),
            container_sort: container_sort.clone(),
            uf_names: uf_names.clone(),
        },
        None,
    );

    if let Some((name, output)) = &primitives.reads {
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
/// per container sort and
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

/// The evidence of each row a container's rebuild reads: a vector of pairs of
/// the row's firing ID and its write index. Interpreting those rows as
/// equalities belongs to the congruence lifter.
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
            reads: &mut Vec<(Value, Value)>,
        ) {
            for (element_sort, element) in sort.inner_values(state.container_values(), value) {
                if element_sort.is_eq_sort() {
                    if seen.insert(element)
                        && let Some((leader, Some((firing, index)))) =
                            lookup_uf_row(state, tables, &element_sort, element, true)
                        && leader != element
                    {
                        reads.push((firing, index));
                    }
                } else if element_sort.is_eq_container_sort() {
                    collect(state, tables, &element_sort, element, seen, reads);
                }
            }
        }
        let mut reads = Vec::new();
        collect(
            &state,
            &self.tables,
            &self.input,
            args[0],
            &mut HashSet::default(),
            &mut reads,
        );
        let pair = |(first, second)| PairContainer {
            do_rebuild_first: false,
            do_rebuild_second: false,
            first,
            second,
        };
        let data = reads.into_iter().map(pair);
        let data = data.map(|read| state.register_container(read)).collect();
        Some(state.register_container(VecContainer {
            do_rebuild: false,
            data,
        }))
    }
}
