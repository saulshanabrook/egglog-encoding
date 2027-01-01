//! Snapshots of the programs in `tests/passes` after each pass, one file per
//! program and pass.

use crate::EGraph;
use crate::passes::{PASSES, Program};
use std::path::{Path, PathBuf};

/// The folder holding the files the program at `path` inputs, if it has
/// one: the program's path without its extension.
fn fact_directory(path: &Path) -> Option<PathBuf> {
    let directory = path.with_extension("");
    directory.is_dir().then_some(directory)
}

/// `source` after each pass, with the pass's name. The passes run one source
/// command at a time, as an e-graph runs them, and a blank line separates
/// what each source command became. Generated names differ from a run's,
/// which also typechecks what the passes emit.
fn after_each_pass(path: &Path) -> Vec<(&'static str, String)> {
    let source = std::fs::read_to_string(path).unwrap();
    let mut graph = EGraph::new_with_proofs();
    graph.fact_directory = fact_directory(path);
    let mut programs = vec![Vec::new(); PASSES.len()];
    for command in graph.parse_program(None, &source).unwrap() {
        let typechecked = graph.typecheck_source_command(command).unwrap();
        let mut program = Program::Typed(typechecked);
        for (pass, blocks) in PASSES.iter().zip(&mut programs) {
            program = pass.run(program, &mut graph).unwrap();
            blocks.push(program.to_string());
        }
    }
    let programs = programs.into_iter().map(|blocks| blocks.join("\n\n"));
    PASSES
        .iter()
        .map(|pass| pass.name())
        .zip(programs)
        .collect()
}

#[test]
fn programs_after_each_pass() {
    let programs = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/passes/*.egg");
    for entry in glob::glob(programs).unwrap() {
        let path = entry.unwrap();
        let name = path.file_stem().unwrap().to_string_lossy();
        let name = name.replace('-', "_");
        // Numbered so a program's snapshots sort in pipeline order.
        for (index, (pass, program)) in after_each_pass(&path).into_iter().enumerate() {
            // Every pass gives a program that runs as written.
            let mut graph = EGraph {
                fact_directory: fact_directory(&path),
                ..EGraph::default()
            };
            graph.parser.ensure_no_reserved_symbols = false;
            if let Err(error) = graph.parse_and_run_program(None, &program) {
                panic!("{name} does not run after {pass}: {error}");
            }
            insta::assert_snapshot!(format!("{name}__{}_{pass}", index + 1), program);
        }
    }
}
