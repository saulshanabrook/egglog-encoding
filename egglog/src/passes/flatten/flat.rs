//! Views of the facts and actions of a flat program.
//!
//! A flat query reads one table in a fact, with variables and literals for
//! the arguments and the output of the read. A flat action list applies every
//! call to variables and literals. The passes after flattening read a program
//! through these views, each of which panics on a fact or action that is not
//! flat.

use crate::ast::{Change, GenericAction, GenericExpr, GenericFact};
use crate::core::ResolvedCall;
use std::fmt::Display;
use std::hash::Hash;

/// Whether a call of `head` reads a table of a resolved program.
pub(crate) fn reads_table(head: &ResolvedCall) -> bool {
    matches!(head, ResolvedCall::Func(_))
}

/// `expr` as a call applied to variables and literals, or `None` if `expr` is
/// a variable or a literal.
pub(crate) fn call<Head: Display, Leaf: Display>(
    expr: &GenericExpr<Head, Leaf>,
) -> Option<(&Head, &[GenericExpr<Head, Leaf>])> {
    let GenericExpr::Call(_, head, args) = expr else {
        return None;
    };
    for arg in args {
        operand(arg);
    }
    Some((head, args))
}

/// `expr`, which must be a variable or a literal.
pub(crate) fn operand<Head: Display, Leaf: Display>(
    expr: &GenericExpr<Head, Leaf>,
) -> &GenericExpr<Head, Leaf> {
    assert!(
        !matches!(expr, GenericExpr::Call(..)),
        "a flat program applies calls to variables and literals, not to {expr}"
    );
    expr
}

/// Whether `expr` holds a call of a head `reads` accepts.
fn holds_read<Head, Leaf>(expr: &GenericExpr<Head, Leaf>, reads: &impl Fn(&Head) -> bool) -> bool {
    match expr {
        GenericExpr::Call(_, head, args) => {
            reads(head) || args.iter().any(|arg| holds_read(arg, reads))
        }
        _ => false,
    }
}

/// A fact of a flat query.
pub(crate) enum FlatFact<'a, Head, Leaf> {
    /// A read of a table: `(head args)`, or `(= output (head args))` with the
    /// two sides in either order. `args` and `output` are variables and
    /// literals.
    Read {
        head: &'a Head,
        args: &'a [GenericExpr<Head, Leaf>],
        output: Option<&'a GenericExpr<Head, Leaf>>,
    },
    /// A fact that reads no table.
    Computation,
}

impl<'a, Head, Leaf> FlatFact<'a, Head, Leaf>
where
    Head: Clone + Display,
    Leaf: Clone + PartialEq + Eq + Display + Hash,
{
    /// `reads` says whether a call of a head reads a table.
    pub(crate) fn new(fact: &'a GenericFact<Head, Leaf>, reads: impl Fn(&Head) -> bool) -> Self {
        type Expr<Head, Leaf> = GenericExpr<Head, Leaf>;
        let read = |expr: &'a Expr<Head, Leaf>| match expr {
            GenericExpr::Call(_, head, args) if reads(head) => Some((head, args.as_slice())),
            _ => None,
        };
        let (call, output) = match fact {
            GenericFact::Fact(expr) => (read(expr), None),
            GenericFact::Eq(_, lhs, rhs) => match (read(lhs), read(rhs)) {
                (Some(call), None) => (Some(call), Some(rhs)),
                (None, Some(call)) => (Some(call), Some(lhs)),
                (None, None) => (None, None),
                (Some(_), Some(_)) => panic!("a flat query reads one table in a fact: {fact}"),
            },
        };
        let Some((head, args)) = call else {
            let sides = match fact {
                GenericFact::Fact(expr) => vec![expr],
                GenericFact::Eq(_, lhs, rhs) => vec![lhs, rhs],
            };
            assert!(
                !sides.into_iter().any(|side| holds_read(side, &reads)),
                "a flat query reads a table at the top of a fact: {fact}"
            );
            return Self::Computation;
        };
        args.iter().chain(output).for_each(|expr| {
            operand(expr);
        });
        Self::Read { head, args, output }
    }
}

/// An action of a flat action list.
pub(crate) enum FlatAction<'a, Head, Leaf> {
    /// `call`, or `(let var call)`, for the call `(head args)`.
    Call {
        var: Option<&'a Leaf>,
        call: &'a GenericExpr<Head, Leaf>,
        head: &'a Head,
        args: &'a [GenericExpr<Head, Leaf>],
    },
    /// `(let var value)` for a variable or literal `value`.
    Alias {
        var: &'a Leaf,
        value: &'a GenericExpr<Head, Leaf>,
    },
    /// A variable or literal standing as an action of its own.
    Value(&'a GenericExpr<Head, Leaf>),
    /// `(set (head args) value)`.
    Set {
        head: &'a Head,
        args: &'a [GenericExpr<Head, Leaf>],
        value: &'a GenericExpr<Head, Leaf>,
    },
    /// `(union lhs rhs)` for two variables or literals.
    Union(&'a GenericExpr<Head, Leaf>, &'a GenericExpr<Head, Leaf>),
    /// A `union` of `target` with `call`, the call `(head args)`, which
    /// [construct-into](mod@crate::passes::construct_into) left in place.
    /// `target_is_lhs` says which operand `target` is.
    Into {
        call: &'a GenericExpr<Head, Leaf>,
        head: &'a Head,
        args: &'a [GenericExpr<Head, Leaf>],
        target: &'a GenericExpr<Head, Leaf>,
        target_is_lhs: bool,
    },
    /// `(delete (head args))` or `(subsume (head args))`.
    Change {
        change: Change,
        head: &'a Head,
        args: &'a [GenericExpr<Head, Leaf>],
    },
    Panic,
}

impl<'a, Head, Leaf> FlatAction<'a, Head, Leaf>
where
    Head: Clone + Display,
    Leaf: Clone + PartialEq + Eq + Display + Hash,
{
    pub(crate) fn new(action: &'a GenericAction<Head, Leaf>) -> Self {
        match action {
            GenericAction::Let(_, var, expr) => match call(expr) {
                Some((head, args)) => Self::Call {
                    var: Some(var),
                    call: expr,
                    head,
                    args,
                },
                None => Self::Alias { var, value: expr },
            },
            GenericAction::Expr(_, expr) => match call(expr) {
                Some((head, args)) => Self::Call {
                    var: None,
                    call: expr,
                    head,
                    args,
                },
                None => Self::Value(expr),
            },
            GenericAction::Set(_, head, args, value) => {
                for arg in args {
                    operand(arg);
                }
                Self::Set {
                    head,
                    args,
                    value: operand(value),
                }
            }
            GenericAction::Union(_, lhs, rhs) => match (call(lhs), call(rhs)) {
                (None, None) => Self::Union(lhs, rhs),
                (Some((head, args)), None) => Self::Into {
                    call: lhs,
                    head,
                    args,
                    target: rhs,
                    target_is_lhs: false,
                },
                (None, Some((head, args))) => Self::Into {
                    call: rhs,
                    head,
                    args,
                    target: lhs,
                    target_is_lhs: true,
                },
                (Some(_), Some(_)) => {
                    panic!("a flat action list unions no two calls, as {action} does")
                }
            },
            GenericAction::Change(_, change, head, args) => {
                for arg in args {
                    operand(arg);
                }
                Self::Change {
                    change: *change,
                    head,
                    args,
                }
            }
            GenericAction::Panic(..) => Self::Panic,
        }
    }
}
