//! Snapshots of the programs in `tests/passes` after each pass of the proof
//! pipeline, one file per program and pass.

use crate::EGraph;
use crate::ast::ResolvedNCommand;
use crate::congruence::{CongruencePass, CongruenceState};
use crate::proofs::congruence_provenance::ProvenanceRegistry;
use crate::proofs::flatten::flatten_program;
use crate::proofs::proof_checker::gather_global_actions;
use crate::proofs::provenance::ProvenanceState;

/// The passes in pipeline order, numbered so a program's snapshots sort that
/// way. The first is the pipeline's input.
const PASSES: [&str; 5] = [
    "1_proof_normal_form",
    "2_flattening",
    "3_global_lowering",
    "4_congruence_lowering",
    "5_provenance_recording",
];

fn printed(program: &[ResolvedNCommand]) -> String {
    let commands = program.iter();
    let commands = commands.map(|command| command.to_command().to_string());
    commands.collect::<Vec<_>>().join("\n")
}

/// `source` after each of [`PASSES`]. The passes run one source command at a
/// time, as the pipeline runs them, and a blank line separates what each
/// source command became. Generated names differ from a run's, which also
/// typechecks what the passes emit.
fn after_each_pass(source: &str) -> [String; 5] {
    let mut graph = EGraph::new_with_proofs();
    let mut congruence = CongruenceState::new(&mut graph.parser.symbol_gen);
    let mut provenance = ProvenanceState::new(
        graph.proof_state.proof_datatype.clone(),
        &mut graph.parser.symbol_gen,
    );
    let mut registry = ProvenanceRegistry::default();
    let mut actions = 0;
    let mut programs: [Vec<String>; 5] = Default::default();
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
        let explicit = explicit.collect::<Vec<_>>().join("\n");
        let recorded = registry.instrument(lowered, &mut graph.parser, &mut provenance);
        let recorded = recorded.iter().map(ToString::to_string);
        let recorded = recorded.collect::<Vec<_>>().join("\n");

        let blocks = [
            printed(&normal),
            printed(&flat),
            printed(&tables),
            explicit,
            recorded,
        ];
        for (program, block) in programs.iter_mut().zip(blocks) {
            program.push(block);
        }
    }
    programs.map(|blocks| blocks.join("\n\n"))
}

#[test]
fn programs_after_each_pass() {
    let programs = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/passes/*.egg");
    for entry in glob::glob(programs).unwrap() {
        let path = entry.unwrap();
        let source = std::fs::read_to_string(&path).unwrap();
        let name = path.file_stem().unwrap().to_string_lossy();
        let name = name.replace('-', "_");
        for (pass, program) in PASSES.iter().zip(after_each_pass(&source)) {
            insta::assert_snapshot!(format!("{name}__{pass}"), program);
        }
    }
}
