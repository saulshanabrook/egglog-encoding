//! Reconstruct derivations of a lowered program from recorded dependencies.

use super::ground::fail;
use super::provenance::{Block, Record};
use crate::sort::{S, VecContainer};
use crate::util::{HashMap, HashSet};
use crate::{EGraph, Error, Value};

/// An index in a [`Derivations`] arena. Dependencies precede their users.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct DerivationId(pub usize);

pub(super) struct Derivation {
    pub block: String,
    pub site: usize,
    pub table: String,
    pub row: Vec<Value>,
    /// Missing reads and an interner's read of its own insertion have no premise.
    pub premises: Vec<Option<DerivationId>>,
}

pub(super) struct Derivations {
    pub nodes: Vec<Derivation>,
}

struct Pending {
    value: Value,
    block: String,
    site: usize,
    table: String,
    record: Record,
    row: Vec<Value>,
    dependencies: Vec<Value>,
    next_dependency: usize,
}

impl Derivations {
    /// Read the dependencies of `roots` without searching for alternate derivations.
    /// All values and the registry must belong to `graph`.
    pub(super) fn extract(
        graph: &EGraph,
        blocks: &HashMap<String, Block>,
        records: &HashMap<String, Record>,
        sites: &HashMap<(String, usize), String>,
        missing: &str,
        read_dependency: &str,
        roots: &[Value],
    ) -> Result<(Self, Vec<DerivationId>), Error> {
        let absent = graph.functions.get(missing).and_then(|table| {
            graph
                .backend
                .lookup_row(table.backend_id, &[])
                .map(|row| row[0])
        });
        let mut nodes: Vec<Derivation> = Vec::new();
        let mut imported: HashMap<Value, DerivationId> = HashMap::default();
        let mut active = HashSet::default();
        let mut read_links = HashMap::default();
        for &root in roots {
            if imported.contains_key(&root) {
                continue;
            }
            let mut pending = vec![read(
                graph,
                records,
                sites,
                root,
                read_dependency,
                absent,
                &mut read_links,
            )?];
            active.insert(root);
            while let Some(top) = pending.last_mut() {
                let next = top.dependencies[top.next_dependency..]
                    .iter()
                    .copied()
                    .find(|dependency| {
                        top.next_dependency += 1;
                        *dependency != top.value
                            && Some(*dependency) != absent
                            && !imported.contains_key(dependency)
                    });
                if let Some(next) = next {
                    if !active.insert(next) {
                        return Err(fail("cyclic recorded derivation"));
                    }
                    pending.push(read(
                        graph,
                        records,
                        sites,
                        next,
                        read_dependency,
                        absent,
                        &mut read_links,
                    )?);
                    continue;
                }
                let mut top = pending.pop().unwrap();
                if !blocks.contains_key(&top.block) {
                    return Err(fail(format!("unknown recorded block {}", top.block)));
                }
                let premises: Vec<_> = top
                    .dependencies
                    .iter()
                    .map(|dependency| {
                        if *dependency == top.value || Some(*dependency) == absent {
                            None
                        } else {
                            Some(imported[dependency])
                        }
                    })
                    .collect();
                if top.record.omits_keys {
                    let premise = premises
                        .first()
                        .copied()
                        .flatten()
                        .ok_or_else(|| fail("a merge record has no old row"))?;
                    let keys = graph.functions[&top.table].func_type.input.len();
                    let mut row = nodes[premise.0].row[..keys].to_vec();
                    row.append(&mut top.row);
                    top.row = row;
                }
                let id = DerivationId(nodes.len());
                nodes.push(Derivation {
                    block: top.block,
                    site: top.site,
                    table: top.table,
                    row: top.row,
                    premises,
                });
                imported.insert(top.value, id);
                active.remove(&top.value);
            }
        }
        let roots = roots.iter().map(|value| imported[value]).collect();
        Ok((Self { nodes }, roots))
    }
}

fn read(
    graph: &EGraph,
    records: &HashMap<String, Record>,
    sites: &HashMap<(String, usize), String>,
    value: Value,
    read_dependency: &str,
    absent: Option<Value>,
    read_links: &mut HashMap<Value, (Value, Value)>,
) -> Result<Pending, Error> {
    for (name, record) in records {
        let Some(table) = graph.functions.get(name) else {
            continue;
        };
        let dependency_end = 2 + record.columns + record.dependencies;
        let trace_start = dependency_end + usize::from(record.read_chain);
        let id_column = trace_start + record.traces;
        let mut found = None;
        graph
            .backend
            .for_each_matching_col(table.backend_id, id_column, value, |row| {
                assert!(found.is_none(), "a record ID identifies one derivation");
                found = Some(row.vals.to_vec());
            });
        if let Some(row) = found {
            let block = graph.backend.base_values().unwrap::<S>(row[0]).to_string();
            let site = graph.backend.base_values().unwrap::<i64>(row[1]);
            let site = usize::try_from(site).map_err(|_| fail("negative recorded site"))?;
            let table = sites
                .get(&(block.clone(), site))
                .ok_or_else(|| fail("unknown recorded effect"))?
                .clone();
            let mut dependencies = row[2 + record.columns..dependency_end].to_vec();
            if record.read_chain {
                let table = &graph.functions[read_dependency];
                let mut next = row[dependency_end];
                let mut reads = Vec::new();
                while Some(next) != absent {
                    let (previous, evidence) = if let Some(&link) = read_links.get(&next) {
                        link
                    } else {
                        let mut link = None;
                        graph
                            .backend
                            .for_each_matching_col(table.backend_id, 2, next, |row| {
                                link = Some((row.vals[0], row.vals[1]));
                            });
                        let link = link.ok_or_else(|| fail("missing recorded read dependency"))?;
                        read_links.insert(next, link);
                        link
                    };
                    reads.push(evidence);
                    next = previous;
                }
                dependencies.extend(reads.into_iter().rev());
            }
            for &trace in &row[trace_start..id_column] {
                let values = graph
                    .backend
                    .container_values()
                    .get_val::<VecContainer>(trace)
                    .ok_or_else(|| fail("missing recorded read trace"))?;
                dependencies.extend(values.data.iter().copied());
            }
            return Ok(Pending {
                value,
                block,
                site,
                table,
                record: record.clone(),
                row: row[2..2 + record.columns].to_vec(),
                dependencies,
                next_dependency: 0,
            });
        }
    }
    Err(fail("missing recorded derivation"))
}
