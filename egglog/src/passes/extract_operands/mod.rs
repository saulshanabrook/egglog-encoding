#![doc = include_str!("mod.md")]

use crate::ast::{ResolvedAction, ResolvedExpr, ResolvedExprExt, ResolvedNCommand, ResolvedVar};
use crate::proofs::proof_checker::evaluated_operands;
use crate::util::{FreshGen, SymbolGen};

/// Bind the operands each `extract` of `program` evaluates to globals named
/// from `names`, in top-level actions before the `extract`.
pub(crate) fn bind_operands(
    program: Vec<ResolvedNCommand>,
    names: &mut SymbolGen,
) -> Vec<ResolvedNCommand> {
    let mut out = Vec::new();
    for command in program {
        match command {
            ResolvedNCommand::Extract(span, expr, variants) => {
                let evaluated = evaluated_operands(&expr, &variants);
                let evaluated: Vec<usize> = evaluated.map(|(index, _)| index).collect();
                let mut operands = [expr, variants];
                for index in evaluated {
                    let global = ResolvedVar {
                        name: names.fresh("operand"),
                        sort: operands[index].output_type(),
                        is_global_ref: true,
                    };
                    let read = ResolvedExpr::Var(span.clone(), global.clone());
                    let value = std::mem::replace(&mut operands[index], read);
                    let binder = ResolvedVar {
                        is_global_ref: false,
                        ..global
                    };
                    let binding = ResolvedAction::Let(span.clone(), binder, value);
                    out.push(ResolvedNCommand::CoreAction(binding));
                }
                let [expr, variants] = operands;
                out.push(ResolvedNCommand::Extract(span, expr, variants));
            }
            ResolvedNCommand::Fail(span, commands) => {
                out.push(ResolvedNCommand::Fail(span, bind_operands(commands, names)));
            }
            other => out.push(other),
        }
    }
    out
}
