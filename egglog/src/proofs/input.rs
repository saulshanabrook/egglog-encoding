//! Materialize the source assertions used to check loaded facts.

use crate::ast::{FunctionSubtype, ResolvedAction, ResolvedExpr, ResolvedNCommand, Span};
use crate::core::ResolvedCall;
use crate::{EGraph, Error};

pub(crate) fn lower_inputs(
    egraph: &EGraph,
    program: Vec<ResolvedNCommand>,
) -> Result<Vec<ResolvedNCommand>, Error> {
    let mut lowered = Vec::with_capacity(program.len());
    for command in program {
        if let ResolvedNCommand::Input {
            span, name, file, ..
        } = &command
        {
            lowered.extend(
                input_actions(egraph, span, name, file)?
                    .into_iter()
                    .map(ResolvedNCommand::CoreAction),
            );
        } else if let ResolvedNCommand::Fail(span, nested) = command {
            // Input errors belong to execution, where `fail` catches them.
            let commands = lower_inputs(egraph, nested.clone()).unwrap_or(nested);
            lowered.push(ResolvedNCommand::Fail(span, commands));
        } else {
            lowered.push(command);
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
