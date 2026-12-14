//! Snapshots of the programs in `tests/passes` after each pass of the proof
//! pipeline.

use crate::EGraph;
use crate::ast::ResolvedNCommand;
use crate::congruence::{CongruencePass, CongruenceState};
use crate::proofs::congruence_provenance::ProvenanceRegistry;
use crate::proofs::flatten::flatten_program;
use crate::proofs::proof_checker::gather_global_actions;
use crate::proofs::provenance::ProvenanceState;

fn printed(program: &[ResolvedNCommand]) -> Vec<String> {
    let commands = program.iter();
    commands
        .map(|command| command.to_command().to_string())
        .collect()
}

/// Each command of `source` in proof normal form, then after every pass that
/// changes it. The passes run in the order the pipeline runs them, one command
/// at a time. Generated names differ from a run's, which also typechecks what
/// the passes emit.
fn passes(source: &str) -> String {
    let mut graph = EGraph::new_with_proofs();
    let mut congruence = CongruenceState::new(&mut graph.parser.symbol_gen);
    let mut provenance = ProvenanceState::new(
        graph.proof_state.proof_datatype.clone(),
        &mut graph.parser.symbol_gen,
    );
    let mut registry = ProvenanceRegistry::default();
    let mut actions = 0;
    let mut out =
        "; Each command in proof normal form, then after every pass that changes it.\n".to_owned();
    for command in graph.parse_program(None, source).unwrap() {
        let normal = graph.resolve_command_before_proofs(command).unwrap();
        let flat = flatten_program(normal.clone());
        let tables = graph.lower_source_globals(flat.clone());
        let types = graph.proof_state.original_typechecking.as_ref().unwrap();
        let lowered = CongruencePass::lower(
            &mut graph.parser,
            &types.type_info,
            &mut congruence,
            tables.clone(),
            actions,
        );
        actions += gather_global_actions(&normal).count();
        let explicit = lowered.iter().map(|item| item.command.to_string());
        let explicit = explicit.collect();
        let recorded = registry.instrument(lowered, &mut graph.parser, &mut provenance);
        let recorded = recorded.iter().map(ToString::to_string).collect();

        let mut shown = printed(&normal);
        out += &format!("\n; ==== proof normal form\n{}\n", shown.join("\n"));
        for (pass, program) in [
            ("flattening", printed(&flat)),
            ("global lowering", printed(&tables)),
            ("congruence lowering", explicit),
            ("provenance recording", recorded),
        ] {
            if program != shown {
                out += &format!("; ---- {pass}\n{}\n", program.join("\n"));
                shown = program;
            }
        }
    }
    out
}

#[test]
fn programs_after_each_pass() {
    let programs = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/passes/*.egg");
    for entry in glob::glob(programs).unwrap() {
        let path = entry.unwrap();
        let source = std::fs::read_to_string(&path).unwrap();
        let name = path.file_stem().unwrap().to_string_lossy();
        insta::assert_snapshot!(name.replace('-', "_"), passes(&source));
    }
}
