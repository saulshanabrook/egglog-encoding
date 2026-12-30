//! Snapshots of the programs in `tests/passes` after each pass of the proof
//! pipeline, one file per program and pass.

use crate::EGraph;
use crate::ast::ResolvedNCommand;
use crate::congruence::{CongruencePass, CongruenceState};
use crate::proofs::congruence_provenance::ProvenanceRegistry;
use crate::proofs::pipeline::PASSES;
use crate::proofs::proof_checker::gather_global_actions;
use crate::proofs::provenance::ProvenanceState;

fn printed(program: &[ResolvedNCommand]) -> String {
    let commands = program.iter();
    let commands = commands.map(|command| command.to_command().to_string());
    commands.collect::<Vec<_>>().join("\n")
}

/// `source` after each pass of the pipeline, with the pass's name. The first
/// is the pipeline's input. The passes run one source command at a time, as
/// the pipeline runs them, and a blank line separates what each source
/// command became. Generated names differ from a run's, which also typechecks
/// what the passes emit.
fn after_each_pass(source: &str) -> Vec<(&'static str, String)> {
    let mut graph = EGraph::new_with_proofs();
    let mut congruence = CongruenceState::new(&mut graph.parser.symbol_gen);
    let mut provenance = ProvenanceState::new(
        graph.proof_state.proof_datatype.clone(),
        &mut graph.parser.symbol_gen,
    );
    let mut registry = ProvenanceRegistry::default();
    let mut actions = 0;
    let mut names = vec!["proof_normal_form"];
    names.extend(PASSES.iter().map(|pass| pass.name));
    names.extend(["congruence_lowering", "provenance_recording"]);
    let mut programs = vec![Vec::new(); names.len()];
    for command in graph.parse_program(None, source).unwrap() {
        let normal = graph.resolve_command_before_proofs(command).unwrap();
        let mut blocks = vec![printed(&normal)];
        let types = graph.proof_state.original_typechecking.as_mut().unwrap();
        let mut program = normal.clone();
        for pass in &PASSES {
            let tables = &mut types.type_info.global_tables;
            program = (pass.lower)(program, &mut graph.parser.symbol_gen, tables);
            blocks.push(printed(&program));
        }
        let lowered = CongruencePass::lower(
            &mut graph.parser,
            &types.type_info,
            &mut congruence,
            program,
            actions,
        );
        actions += gather_global_actions(&normal).count();
        let explicit = lowered.iter().map(|item| item.command.to_string());
        blocks.push(explicit.collect::<Vec<_>>().join("\n"));
        let recorded = registry.instrument(lowered, &mut graph.parser, &mut provenance);
        let recorded = recorded.iter().map(ToString::to_string);
        blocks.push(recorded.collect::<Vec<_>>().join("\n"));
        for (program, block) in programs.iter_mut().zip(blocks) {
            program.push(block);
        }
    }
    let programs = programs.into_iter().map(|blocks| blocks.join("\n\n"));
    names.into_iter().zip(programs).collect()
}

#[test]
fn programs_after_each_pass() {
    let programs = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/passes/*.egg");
    for entry in glob::glob(programs).unwrap() {
        let path = entry.unwrap();
        let source = std::fs::read_to_string(&path).unwrap();
        let name = path.file_stem().unwrap().to_string_lossy();
        let name = name.replace('-', "_");
        // Numbered so a program's snapshots sort in pipeline order.
        for (index, (pass, program)) in after_each_pass(&source).into_iter().enumerate() {
            insta::assert_snapshot!(format!("{name}__{}_{pass}", index + 1), program);
        }
    }
}
