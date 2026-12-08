//! Record a lowered program's firings, keeping what each means for the
//! program before lowering.

use super::congruence_lifting::lift;
use super::proof_builder::ProofBuilder;
use super::proof_format::ProofId;
use super::provenance::{ActionList, ProvenanceState, instrument};
use super::provenance_extraction::{Derivations, Evidence};
use crate::ast::{Command, Parser};
use crate::congruence::{Origin, Program};
use crate::util::HashMap;
use crate::{EGraph, Error, TermId};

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
        program: Program,
        parser: &mut Parser,
        state: &mut ProvenanceState,
    ) -> Vec<Command> {
        debug_assert_eq!(
            (self.lists.len(), self.writes.len()),
            (state.next_list, state.next_write)
        );
        let (commands, origins): (Vec<_>, Vec<_>) = program
            .commands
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

    /// Prove the rows with evidence `roots`. The proofs are about the program
    /// `graph` checks proofs against, with its queries flattened; `globals`
    /// gives the term that program binds each global to.
    pub(super) fn lift(
        &self,
        graph: &EGraph,
        roots: &[Evidence],
        globals: &HashMap<String, TermId>,
        proofs: &mut ProofBuilder<'_>,
    ) -> Result<Vec<ProofId>, Error> {
        let (derivations, roots) =
            Derivations::extract(graph, &self.lists, &self.writes, &self.missing, roots)?;
        let lifted = lift(
            graph,
            graph.proof_checking_program(),
            &self.lists,
            &self.origins,
            globals,
            &derivations,
            proofs,
        )?;
        Ok(roots.iter().map(|id| lifted[id.0]).collect())
    }
}
