pub(crate) mod congruence;
pub(crate) mod congruence_lifting;
pub(crate) mod congruence_query;
pub(crate) mod congruence_rebuild;
pub(crate) mod flatten;
pub(crate) mod ground;
mod ground_evidence;
pub(crate) mod proof_certificate;
pub(crate) mod proof_checker;
pub(crate) mod proof_container_rebuild;
pub(crate) mod proof_encoding_helpers;
pub(crate) mod proof_extraction;
pub(crate) mod proof_extractor;
#[cfg(test)]
mod proof_flat_table_tests;
pub(crate) mod proof_format;
pub(crate) mod proof_fresh;
pub(crate) mod proof_head;
pub(crate) mod proof_normal_form;
pub(crate) mod proof_recording;
pub(crate) mod proof_simplification;
#[cfg(test)]
mod proof_term_free_tests;
pub(crate) mod proof_tests;
