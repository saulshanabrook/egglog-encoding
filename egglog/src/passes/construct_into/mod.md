Build a `union`'s constructor operand into the other operand's e-class.

A flat action list builds a term before it unions the term with another
value:

```text
(let v (Add b a))
(union lhs v)
```

Lowered as written, the first action gives the term an e-class of its own and
the second merges that e-class with `lhs`. This pass moves the call into the
`union`:

```text
(union lhs (Add b a))
```

Congruence lowering writes such a `union` as one row of the constructor's
table whose e-class is `lhs`, so no other e-class is made.

A call moves only when the `union` is the one action that reads its variable
and every action between the two is a `let` of a variable, a literal, or a
call that reads or builds a row. A call does not move past a primitive call,
which can fail and end the action list. When both operands qualify, the one
bound later moves. The pass also drops a `union` of a variable with
itself.

The result is ordinary egglog with the same meaning, and the actions conclude
what they did before the pass: the term exists and equals the other operand.
A proof about the result is therefore a proof about the program before the
pass. [`construct_into`] reports which action each resulting action comes
from, for clients that report positions in the program as written.
