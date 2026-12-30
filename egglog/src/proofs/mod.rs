#![doc = include_str!("proof_encoding.md")]

pub(crate) mod container_primitives;
pub(crate) mod ground;
mod ground_evidence;
pub(crate) mod input;
pub(crate) mod proof_builder;
pub(crate) mod proof_certificate;
pub(crate) mod proof_checker;
pub(crate) mod proof_extraction;
#[cfg(test)]
mod proof_flat_table_tests;
pub(crate) mod proof_format;
pub(crate) mod proof_head;
pub(crate) mod proof_normal_form;
pub(crate) mod proof_origin;
pub(crate) mod proof_simplification;
pub(crate) mod proof_support;
pub(crate) mod proof_tests;
pub(crate) mod state;
pub(crate) mod table_primitives;
