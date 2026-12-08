//! Reconstruct derivations of a lowered program from recorded firings.

use super::ground::fail;
use super::provenance::{Block, Record, Site};
use crate::sort::VecContainer;
use crate::util::{HashMap, HashSet};
use crate::{EGraph, Error, Value};
use egglog_bridge::TableAction;
use egglog_core_relations::ExecutionState;
use std::rc::Rc;

/// An index in a [`Derivations`] arena. Dependencies precede their users.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct DerivationId(pub usize);

/// A row's evidence: the firing that wrote it and the index of that write.
pub(super) type Evidence = (Value, Value);

/// The derivation of one row a firing wrote.
pub(super) struct Derivation {
    pub block: String,
    pub site: usize,
    /// For a write that orders two operands, whether the second was larger.
    pub swapped: bool,
    pub table: String,
    /// The values of the block's recorded variables in this firing.
    pub vars: Rc<[Value]>,
    /// The rows the write depends on. The first `reads` align with the
    /// block's reads: its query matches, then the lookups made before the
    /// write. Traced reads follow. A lookup that found no row has no premise.
    pub premises: Vec<Option<DerivationId>>,
    pub reads: usize,
}

pub(super) struct Derivations {
    pub nodes: Vec<Derivation>,
}

struct Firing {
    vars: Rc<[Value]>,
    premises: Vec<Evidence>,
    lookups: Vec<Evidence>,
    traced: Vec<Evidence>,
}

struct Pending {
    evidence: Evidence,
    block: String,
    site: usize,
    swapped: bool,
    table: String,
    vars: Rc<[Value]>,
    dependencies: Vec<Evidence>,
    reads: usize,
    next_dependency: usize,
}

struct Reader<'a> {
    graph: &'a EGraph,
    blocks: &'a HashMap<String, Block>,
    records: &'a HashMap<String, Record>,
    sites: &'a HashMap<usize, Site>,
    tables: HashMap<&'a str, TableAction>,
    firings: HashMap<Value, Rc<Firing>>,
}

impl Derivations {
    /// Read the dependencies of `roots` without searching for alternate derivations.
    /// All values and the registry must belong to `graph`.
    pub(super) fn extract(
        graph: &EGraph,
        blocks: &HashMap<String, Block>,
        records: &HashMap<String, Record>,
        sites: &HashMap<usize, Site>,
        missing: &str,
        roots: &[Evidence],
    ) -> Result<(Self, Vec<DerivationId>), Error> {
        let absent = graph.functions.get(missing).and_then(|table| {
            graph
                .backend
                .lookup_row(table.backend_id, &[])
                .map(|row| row[0])
        });
        let mut reader = Reader {
            graph,
            blocks,
            records,
            sites,
            tables: HashMap::default(),
            firings: HashMap::default(),
        };
        graph.backend.with_execution_state(None, |state| {
            let mut nodes: Vec<Derivation> = Vec::new();
            let mut imported: HashMap<Evidence, DerivationId> = HashMap::default();
            let mut active = HashSet::default();
            for &root in roots {
                if imported.contains_key(&root) {
                    continue;
                }
                let mut pending = vec![reader.read(state, root)?];
                active.insert(root);
                while let Some(top) = pending.last_mut() {
                    let own = top.evidence;
                    let next = top.dependencies[top.next_dependency..]
                        .iter()
                        .copied()
                        .find(|dependency| {
                            top.next_dependency += 1;
                            *dependency != own
                                && Some(dependency.0) != absent
                                && !imported.contains_key(dependency)
                        });
                    if let Some(next) = next {
                        if !active.insert(next) {
                            return Err(fail("cyclic recorded derivation"));
                        }
                        pending.push(reader.read(state, next)?);
                        continue;
                    }
                    let top = pending.pop().unwrap();
                    let premises = top
                        .dependencies
                        .iter()
                        .map(|dependency| {
                            (*dependency != top.evidence && Some(dependency.0) != absent)
                                .then(|| imported[dependency])
                        })
                        .collect();
                    let id = DerivationId(nodes.len());
                    nodes.push(Derivation {
                        block: top.block,
                        site: top.site,
                        swapped: top.swapped,
                        table: top.table,
                        vars: top.vars,
                        premises,
                        reads: top.reads,
                    });
                    imported.insert(top.evidence, id);
                    active.remove(&top.evidence);
                }
            }
            let roots = roots.iter().map(|evidence| imported[evidence]).collect();
            Ok((Self { nodes }, roots))
        })
    }
}

impl<'a> Reader<'a> {
    fn read(&mut self, state: &ExecutionState<'_>, evidence: Evidence) -> Result<Pending, Error> {
        let index = self.graph.backend.base_values().unwrap::<i64>(evidence.1);
        let index = usize::try_from(index).map_err(|_| fail("negative recorded write"))?;
        let sites = self.sites;
        let site = sites
            .get(&(index / 2))
            .ok_or_else(|| fail("unknown recorded write"))?;
        let firing = self.firing(state, &site.block, evidence.0)?;
        let dependencies = firing
            .premises
            .iter()
            .chain(&firing.lookups[..site.reads])
            .chain(&firing.traced)
            .copied()
            .collect();
        Ok(Pending {
            evidence,
            block: site.block.clone(),
            site: site.site,
            swapped: index % 2 == 1,
            table: site.table.clone(),
            vars: firing.vars.clone(),
            dependencies,
            reads: firing.premises.len() + site.reads,
            next_dependency: 0,
        })
    }

    /// The firing of `block` with this ID.
    fn firing(
        &mut self,
        state: &ExecutionState<'_>,
        block: &str,
        id: Value,
    ) -> Result<Rc<Firing>, Error> {
        if let Some(firing) = self.firings.get(&id) {
            return Ok(firing.clone());
        }
        let graph = self.graph;
        let blocks = self.blocks;
        let (relation, record) = blocks
            .get(block)
            .and_then(|block| block.relation.as_deref())
            .and_then(|relation| self.records.get_key_value(relation))
            .ok_or_else(|| fail(format!("unknown recorded block {block}")))?;
        let table = match self.tables.get(relation.as_str()) {
            Some(table) => table,
            None => {
                let table = graph
                    .functions
                    .get(relation)
                    .ok_or_else(|| fail("missing recorded firing"))?;
                self.tables
                    .entry(relation)
                    .or_insert(TableAction::new(&graph.backend, table.backend_id))
            }
        };
        let traces = record.vars + 2 * (record.premises + record.reads);
        let id_column = traces + record.traces;
        let mut found = None;
        table.for_each_matching_col(state, id_column, id, |row| {
            assert!(found.is_none(), "a firing ID identifies one firing");
            found = Some(row.vals.to_vec());
        });
        let row = found.ok_or_else(|| fail("missing recorded firing"))?;
        let evidence = |columns: &[Value]| -> Vec<Evidence> {
            columns.chunks(2).map(|pair| (pair[0], pair[1])).collect()
        };
        let lookups = record.vars + 2 * record.premises;
        let mut traced = Vec::new();
        for &trace in &row[traces..id_column] {
            let values = graph
                .backend
                .container_values()
                .get_val::<VecContainer>(trace)
                .ok_or_else(|| fail("missing recorded read trace"))?;
            traced.extend(evidence(&values.data));
        }
        let firing = Rc::new(Firing {
            vars: row[..record.vars].into(),
            premises: evidence(&row[record.vars..lookups]),
            lookups: evidence(&row[lookups..traces]),
            traced,
        });
        self.firings.insert(id, firing.clone());
        Ok(firing)
    }
}
