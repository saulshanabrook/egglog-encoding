//! Loading `(input …)` files as source actions.

use crate::ast::{FunctionSubtype, ResolvedAction, ResolvedExpr, ResolvedNCommand, Span};
use crate::core::ResolvedCall;
use crate::{EGraph, Error};

/// Replace each `(input …)` command with one top-level action per row of its
/// file. An input inside `fail` whose file cannot be read becomes a `panic`
/// with the error, so the failure happens where `fail` catches it.
pub(crate) fn lower_inputs(
    egraph: &EGraph,
    program: Vec<ResolvedNCommand>,
) -> Result<Vec<ResolvedNCommand>, Error> {
    lower(egraph, program, false)
}

fn lower(
    egraph: &EGraph,
    program: Vec<ResolvedNCommand>,
    failing: bool,
) -> Result<Vec<ResolvedNCommand>, Error> {
    let mut lowered = Vec::with_capacity(program.len());
    for command in program {
        match command {
            ResolvedNCommand::Input { span, name, file } => {
                match input_actions(egraph, &span, &name, &file) {
                    Ok(actions) => {
                        lowered.extend(actions.into_iter().map(ResolvedNCommand::CoreAction));
                    }
                    Err(error) if failing => lowered.push(ResolvedNCommand::CoreAction(
                        ResolvedAction::Panic(span, error.to_string()),
                    )),
                    Err(error) => return Err(error),
                }
            }
            ResolvedNCommand::Fail(span, nested) => {
                lowered.push(ResolvedNCommand::Fail(span, lower(egraph, nested, true)?));
            }
            command => lowered.push(command),
        }
    }
    Ok(lowered)
}

fn input_actions(
    egraph: &EGraph,
    span: &Span,
    name: &str,
    file: &str,
) -> Result<Vec<ResolvedAction>, Error> {
    let function_type = egraph
        .proof_state
        .original_typechecking
        .as_ref()
        .and_then(|typechecker| typechecker.type_info.get_func_type(name))
        .unwrap_or_else(|| panic!("Unrecognized function name {name}"))
        .clone();
    let rows =
        EGraph::read_input_file(egraph.fact_directory.as_deref(), &function_type, span, file)?;
    let mut actions = vec![];
    for row in rows {
        let mut expressions = row
            .into_iter()
            .map(|literal| ResolvedExpr::Lit(span.clone(), literal));
        let inputs = expressions
            .by_ref()
            .take(function_type.input.len())
            .collect::<Vec<_>>();
        actions.push(if function_type.subtype == FunctionSubtype::Constructor {
            ResolvedAction::Expr(
                span.clone(),
                ResolvedExpr::Call(
                    span.clone(),
                    ResolvedCall::Func(function_type.clone()),
                    inputs,
                ),
            )
        } else {
            let output = expressions
                .next()
                .expect("custom input row must contain its output value");
            ResolvedAction::Set(
                span.clone(),
                ResolvedCall::Func(function_type.clone()),
                inputs,
                output,
            )
        });
    }
    Ok(actions)
}
