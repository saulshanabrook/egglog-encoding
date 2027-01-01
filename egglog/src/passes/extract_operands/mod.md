Evaluate the operands of an `extract` in top-level actions of their own.

An `extract` evaluates its operands as actions before it extracts, so it can
build terms:

```text
(extract (F (A)) 2)
```

The passes after this one lower rules and actions and leave other commands
alone. This pass therefore binds each operand the command evaluates to a
global, in a top-level action before it:

```text
(let @operand (F (A)))
(extract @operand 2)
```

The `let` is lowered, recorded, and lifted like one the program wrote, which
gives the terms it builds their proofs.

An operand is evaluated if it is a call, unless the call reads the root of a
zero-argument function. That read builds no term and stays in the `extract`,
as do variables and literals. See
[`evaluated_operands`](crate::proofs::proof_checker::evaluated_operands).

The proof checker counts the same operands among the top-level actions of the
program the pass takes, in the same order. So each `let` has the number of the
operand it binds, and a proof about the program the pass gives is a proof
about the program it takes: the pass's lift changes nothing.

An `extract` fails if a root it reads has no row. The operands bound before
it have been evaluated by then, where the `extract` as written evaluates them
in order and stops at the missing row.
