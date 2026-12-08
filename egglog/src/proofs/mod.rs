#![doc = include_str!("proof_encoding.md")]

pub(crate) mod congruence_lifting;
pub(crate) mod congruence_provenance;
pub(crate) mod flatten;
pub(crate) mod ground;
mod ground_evidence;
pub(crate) mod input;
pub(crate) mod proof_builder;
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
pub(crate) mod proof_origin;
pub(crate) mod proof_simplification;
pub(crate) mod proof_tests;
pub(crate) mod provenance;
#[cfg(test)]
mod provenance_container_tests;
mod provenance_extraction;
pub(crate) mod state;
