//! Source typing, proof configuration, and reconstruction names.

use crate::EGraph;
use crate::util::{FreshGen, HashMap, SymbolGen};

#[derive(Clone)]
pub(crate) struct EncodingState {
    pub uf_parent: HashMap<String, String>,
    /// Source action count, preserved across `pop` for proof reconstruction.
    pub global_actions_numbered: usize,
    /// The source typing environment when congruence lowering is enabled.
    pub original_typechecking: Option<Box<EGraph>>,
    pub proofs_enabled: bool,
    pub proof_testing: bool,
    /// Whether extracted proofs are verified.
    pub verify_proofs: bool,
    /// The sort of the IDs naming recorded firings.
    pub proof_datatype: String,
    /// Test-only knob: annotate RHS-reading rules `:naive` (the safe
    /// whole-database baseline) instead of `:unsafe-seminaive`, so tests can
    /// assert the two produce the same database.
    pub force_proof_naive: bool,
    /// Preserve rule premises when an extension translates the extracted proof.
    pub simplify_proofs: bool,
}

impl EncodingState {
    pub(crate) fn new(symbol_gen: &mut SymbolGen) -> Self {
        Self {
            uf_parent: HashMap::default(),
            global_actions_numbered: 0,
            original_typechecking: None,
            proofs_enabled: false,
            proof_datatype: symbol_gen.fresh("Proof"),
            proof_testing: false,
            verify_proofs: true,
            force_proof_naive: false,
            simplify_proofs: true,
        }
    }
}
