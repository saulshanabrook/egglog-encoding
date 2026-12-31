//! Snapshots of the programs in `tests/passes` after each pass, one file per
//! program and pass.

use crate::EGraph;
use crate::passes::{PASSES, Program};

/// `source` after each pass, with the pass's name. The first is the input of
/// the passes. The passes run one source command at a time, as an e-graph
/// runs them, and a blank line separates what each source command became.
/// Generated names differ from a run's, which also typechecks what the
/// passes emit.
fn after_each_pass(source: &str) -> Vec<(&'static str, String)> {
    let mut graph = EGraph::new_with_proofs();
    let mut names = vec!["proof_normal_form"];
    names.extend(PASSES.iter().map(|pass| pass.name));
    let mut programs = vec![Vec::new(); names.len()];
    for command in graph.parse_program(None, source).unwrap() {
        let normal = graph.resolve_command_before_proofs(command).unwrap();
        let mut program = Program::Typed(normal);
        let mut blocks = vec![program.to_string()];
        for pass in &PASSES {
            program = (pass.lower)(program, &mut graph);
            blocks.push(program.to_string());
        }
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
            // Every pass gives a program that runs as written.
            let mut graph = EGraph::default();
            graph.parser.ensure_no_reserved_symbols = false;
            if let Err(error) = graph.parse_and_run_program(None, &program) {
                panic!("{name} does not run after {pass}: {error}");
            }
            insta::assert_snapshot!(format!("{name}__{}_{pass}", index + 1), program);
        }
    }
}
