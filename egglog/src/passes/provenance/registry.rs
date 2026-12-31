//! Record a lowered program's firings, keeping what each means for the
//! program before lowering.

use super::{ActionList, ProvenanceState, instrument};
use crate::ast::{Command, Parser};
use crate::passes::congruence::{LoweredCommand, Origin};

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
}
