//! Record a lowered program's firings, keeping what each means for the
//! program before lowering.

use super::extraction::{Derivations, Evidence};
use super::{ActionList, ProvenanceState, instrument};
use crate::ast::{Command, Parser};
use crate::passes::Lowered;
use crate::passes::congruence::lifting::lift;
use crate::passes::congruence::{LoweredCommand, Origin};
use crate::proofs::proof_builder::ProofBuilder;
use crate::proofs::proof_format::ProofId;
use crate::{EGraph, Error};

/// The recorded action lists of a lowered program, and what each means for
/// the program before lowering.
#[derive(Clone, Default)]
pub(crate) struct ProvenanceRegistry {
    /// The recorded action lists by number.
    pub lists: Vec<ActionList>,
    /// What a firing of each of `lists` means, or `None` if it proves no
    /// equality.
    pub origins: Vec<Option<Origin>>,
    /// The action list and position of each write, by the write's number.
    pub writes: Vec<(usize, usize)>,
    pub missing: String,
}

impl ProvenanceRegistry {
    /// Instrument the next commands of the program this registry describes.
    pub(crate) fn instrument(
        &mut self,
        program: Vec<LoweredCommand>,
        parser: &mut Parser,
        state: &mut ProvenanceState,
    ) -> Vec<Command> {
        debug_assert_eq!(
            (self.lists.len(), self.writes.len()),
            (state.next_list, state.next_write)
        );
        let (commands, origins): (Vec<_>, Vec<_>) = program
            .into_iter()
            .map(|item| (item.command, item.origin))
            .unzip();
        let recorded = instrument(commands, parser, state);
        for (command, list) in recorded.lists {
            self.lists.push(list);
            self.origins.push(origins[command].clone());
        }
        self.writes.extend(recorded.writes);
        self.missing.clone_from(&state.missing);
        recorded.commands
    }

    /// Prove the rows with evidence `roots`. The proofs are about `source`,
    /// the program `graph` checks proofs against as congruence lowering took
    /// it.
    pub(crate) fn lift(
        &self,
        graph: &EGraph,
        source: &Lowered,
        roots: &[Evidence],
        proofs: &mut ProofBuilder,
    ) -> Result<Vec<ProofId>, Error> {
        let (derivations, roots) =
            Derivations::extract(graph, &self.lists, &self.writes, &self.missing, roots)?;
        let lifted = lift(
            graph,
            source,
            &self.lists,
            &self.origins,
            &derivations,
            proofs,
        )?;
        Ok(roots.iter().map(|id| lifted[id.0]).collect())
    }
}
