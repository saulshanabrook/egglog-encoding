//! Lower provenance annotations to append-only recording operations.
//!
//! Congruence lowering decides what a record means and which premises it needs.
//! This pass only decides how to store it: each occurrence allocates an immutable
//! row, with its fresh ID in the final column. It does not interpret equalities,
//! union-find operations, source rules, or the recipes packed into a record.

use std::fmt;

use crate::ast::{Action, Command, Expr, FunctionRole, GenericCommand, Parser, Schema, Span};
use crate::util::{FreshGen, HashMap, SymbolGen};

/// An operation in the union-free intermediate program. Record operations are
/// annotations, not executable source functions: only this pass chooses their
/// storage primitive. Ordinary calls include reads of previously recorded rows.
#[derive(Clone)]
pub(crate) enum Operation {
    Call(String),
    Record(String),
}

impl fmt::Display for Operation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Call(name) => name.fmt(f),
            Self::Record(relation) => write!(f, "record[{relation}]"),
        }
    }
}

/// Congruence lowering's output, before choosing executable recording operations.
pub(crate) struct CongruenceProgram {
    commands: Vec<Statement>,
}

enum Statement {
    Core(Box<GenericCommand<Operation, String>>),
    Fail(Span, CongruenceProgram),
    RecordSchema {
        span: Span,
        name: String,
        fields: Vec<String>,
        id_sort: String,
    },
}

/// The string emitter uses fresh temporary call names only until parsing its
/// output. This table turns those names into typed annotations at the boundary;
/// none are registered as primitives or exposed in an executable program.
#[derive(Default)]
pub(crate) struct Records {
    calls: HashMap<String, String>,
    relations: HashMap<String, String>,
    schemas: HashMap<String, (String, Vec<String>, String)>,
}

impl Records {
    /// Declare an abstract record signature. A fresh, private marker carries its
    /// position through the string emitter without invoking source declaration
    /// macros. The field sorts are resolved names, never sort expressions. The
    /// final ID column and table policy belong to the recording pass.
    pub(crate) fn signature(
        &mut self,
        name: &str,
        fields: &str,
        id_sort: &str,
        names: &mut SymbolGen,
    ) -> String {
        let marker = names.fresh("record_schema");
        self.schemas.insert(
            marker.clone(),
            (
                name.to_owned(),
                fields.split_whitespace().map(str::to_owned).collect(),
                id_sort.to_owned(),
            ),
        );
        format!("({marker})")
    }

    pub(crate) fn call(&mut self, relation: &str, names: &mut SymbolGen) -> String {
        if let Some(call) = self.relations.get(relation) {
            return call.clone();
        }
        let call = names.fresh("record");
        self.calls.insert(call.clone(), relation.to_owned());
        self.relations.insert(relation.to_owned(), call.clone());
        call
    }

    pub(crate) fn finish(&self, commands: Vec<Command>) -> CongruenceProgram {
        CongruenceProgram {
            commands: commands
                .into_iter()
                .map(|command| {
                    if let Command::Fail(span, nested) = command {
                        return Statement::Fail(span, self.finish(nested));
                    }
                    if let Command::Action(Action::Expr(_, Expr::Call(span, marker, args))) =
                        &command
                        && args.is_empty()
                        && let Some((name, fields, id_sort)) = self.schemas.get(marker)
                    {
                        return Statement::RecordSchema {
                            span: span.clone(),
                            name: name.clone(),
                            fields: fields.clone(),
                            id_sort: id_sort.clone(),
                        };
                    }
                    Statement::Core(Box::new(command.map_symbols(
                        &mut |name| match self.calls.get(&name) {
                            Some(relation) => Operation::Record(relation.clone()),
                            None => Operation::Call(name),
                        },
                        &mut |name| name,
                    )))
                })
                .collect(),
        }
    }
}

/// Compile every recording occurrence, including ones in FD merges and nested
/// action blocks. The existing row backend fuses fresh-ID allocation and row
/// insertion, retaining duplicates and the order of effects in the input.
pub(crate) fn record(program: CongruenceProgram, parser: &mut Parser) -> Vec<Command> {
    program
        .commands
        .into_iter()
        .flat_map(|statement| match statement {
            Statement::Fail(span, nested) => vec![Command::Fail(span, record(nested, parser))],
            Statement::RecordSchema {
                span,
                name,
                mut fields,
                id_sort,
            } => {
                fields.push(id_sort);
                let declaration = Command::Function {
                    span,
                    name,
                    schema: Schema {
                        input: fields,
                        outputs: vec!["Unit".into()],
                    },
                    merge: None,
                    hidden: true,
                    role: FunctionRole::TermNode,
                    unextractable: false,
                    identity_vals: None,
                    cost: None,
                };
                if parser.can_share_generated_terms() {
                    vec![declaration]
                } else {
                    // Generated function declarations have historically passed
                    // through parser hooks. Keep that extension contract when
                    // recording materializes a signature into its storage table.
                    let reserved = parser.ensure_no_reserved_symbols;
                    parser.ensure_no_reserved_symbols = false;
                    let parsed = parser.get_program_from_string(None, &declaration.to_string());
                    parser.ensure_no_reserved_symbols = reserved;
                    parsed.expect("internally generated recording declaration must parse")
                }
            }
            Statement::Core(command) => vec![command.map_symbols(
                &mut |operation| match operation {
                    Operation::Call(name) => name,
                    Operation::Record(relation) => super::proof_fresh::mint_prim_name(&relation),
                },
                &mut |name| name,
            )],
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::EGraph;

    #[test]
    fn records_preserve_duplicate_occurrences_and_merge_effects() {
        // No equality encoding is involved: an arbitrary trace schema must
        // retain two identical events and an event emitted by a function merge.
        let mut graph = EGraph::default();
        let mut records = Records::default();
        let signature = records.signature("Trace", "i64", "Ticket", &mut graph.parser.symbol_gen);
        let event = records.call("Trace", &mut graph.parser.symbol_gen);
        graph.parser.ensure_no_reserved_symbols = false;
        let source = format!(
            "(sort Ticket)
             {signature}
             (function state () i64 :merge ((let event ({event} old)) new))
             (begin (let a ({event} 1)) (let b ({event} 1)))
             (set (state) 1)
             (set (state) 2)"
        );
        let commands = graph.parse_program(None, &source).unwrap();
        let commands = record(records.finish(commands), &mut graph.parser);
        graph.run_program(commands).unwrap();
        assert_eq!(
            graph
                .backend
                .table_size(graph.functions["Trace"].backend_id),
            3
        );
        graph
            .parse_and_run_program(None, "(check (= (state) 2))")
            .unwrap();
    }

    #[test]
    fn private_signatures_do_not_invoke_source_relation_macros() {
        let mut graph = EGraph::new_with_proofs();
        graph
            .parser
            .add_command_macro(std::sync::Arc::new(crate::ast::SimpleMacro::new(
                "relation",
                |_, _, _| panic!("the source declares no relations"),
            )));
        graph
            .parse_and_run_program(
                None,
                "(datatype E (A) (B)) (union (A) (B)) (prove (= (A) (B)))",
            )
            .unwrap();
    }

    #[test]
    fn signatures_inside_fail_preserve_declaration_restrictions() {
        let mut graph = EGraph::default();
        let mut records = Records::default();
        let signature = records.signature("Trace", "i64", "Ticket", &mut graph.parser.symbol_gen);
        graph.parser.ensure_no_reserved_symbols = false;
        let commands = graph
            .parse_program(None, &format!("(sort Ticket) (fail {signature})"))
            .unwrap();
        let commands = record(records.finish(commands), &mut graph.parser);
        let error = graph.run_program(commands).unwrap_err();
        assert!(
            matches!(error, crate::Error::DesugarError(_, ref message) if message.contains("definitions")),
            "{error:?}"
        );
        assert!(!graph.functions.contains_key("Trace"));
    }
}
