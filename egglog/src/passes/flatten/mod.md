Flatten queries and actions, and recover the premises of the queries as
written.

## Forward transformation

The pass runs after [global lowering](crate::ast::remove_globals) on a program
in [proof normal form](crate::proofs::proof_normal_form). It binds nested calls to
fresh variables, keeping each binding before what uses it.

In a query, each fact is left reading at most one table, with variables and
literals for the arguments and the output of the read. For example,

```text
(= (Add (Num 1) x) result)
```

becomes

```text
(= v0 (Num 1))
(= (Add v0 x) result)
```

Here `v0` is fresh. The original root fact stays in its original premise order.
A fact that equates a read with another call binds its left side too, after
the bindings nested in both sides.

A computation over primitives alone stays whole. A primitive call is bound
only where a read takes its value, so every variable the pass adds to a query
is a column of a row the query matches. Proof lifting takes the value of each
such variable from that row. It could not always compute one for a primitive
nested in a test: `(guard (bool-!= a b))` over e-classes compares them as the
e-graph holds them, which their terms do not determine.

In an action list, every call is applied to variables and literals, and each
nested call gets its own `let`:

```text
(union lhs (Add (Num 1) x))
```

becomes

```text
(let v0 (Num 1))
(let v1 (Add v0 x))
(union lhs v1)
```

A `let` of a call and a call standing as an action keep their outermost call.
The result of a function's merge is flattened into the merge's actions.

[`flatten_program`] applies this to the commands of a program, including
those inside `fail`, and makes a block of each top-level action. [`flat_rule`],
[`flat_actions`], and [`flat_merge`] flatten one rule, action list, or merge.
All are deterministic, so a flat form can be recomputed from what it
flattens. [`flat`] gives the passes after this one checked views of flat
facts and actions.

## Lifting proofs

[`lift`] takes the rules of the program before flattening and a proof about the
flattened program, and rewrites it into a proof about the original program.
Only rule steps change. A step of a flattened rule has one premise for each
flat fact and binds the fresh variables. The lifted step has one premise for
each fact the rule was written with and binds only the rule's own variables.

Flattening an action list changes no conclusion of the list, so proofs need
no change for it.

The lifter keeps no record of the forward pass. A nested call's binding is
emitted before the fact that uses it, and that call's own nested bindings
before it. The lifter walks the original fact in the same order and takes the
next flat premise at each call that flattening bound. Congruence with the
binding's proof puts the call back in place of its variable.

For the example, let `p` prove `v0 = Num(1)` and let `q` prove
`Add(v0, x) = result`. Symmetry turns `q` into `result = Add(v0, x)`.
Congruence with `p` at the first argument gives `result = Add(Num(1), x)`;
symmetry restores the source orientation. The proof uses existing evidence
for the child's existence.

The variable of a primitive call stands for the term the call evaluates to,
so its binding is taken and no congruence is needed. Where the left side of a
fact was bound, the binding proves the variable equals the left call and the
remaining fact that it equals the right side; the two compose into the fact
as written.

Custom-function facts retain the reflexive premise required by proof normal
form. The lifter first restores the written arguments, then derives that
reflexive premise from the resulting equality. Auxiliary bindings do not
become additional premises in the source certificate.

## Shared traversal and frontend responsibilities

[`flatten_pattern`](crate::flatten::flatten_pattern) visits the source tree and
records each atom's source path and child positions. Its callbacks select which
arguments are bound and supply fresh variables. Atom indices follow source
preorder; emitted query facts can use a different order.

The proof frontend emits child bindings before parent facts, the order its
lifter consumes them in.

The slotted frontend keeps rigid slots and constant children inline where its
matching rules require them, refreshes shadowed names, and builds flattened
rewrites with free-name and renaming conditions. Its `unflatten` module lifts
slotted proofs, including alpha-equivalence and equivariance. Those decisions
remain specific to the slotted language.
