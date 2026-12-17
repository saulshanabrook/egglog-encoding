Flatten normalized queries into constructor facts and recover their source premises.

## Forward transformation

The pass runs after [proof normal form](super::proof_normal_form). It introduces
fresh query variables for nested constructor calls, keeping each binding before
the facts that use it. For example,

```text
(= (Add (Num 1) x) result)
```

becomes

```text
(= v0 (Num 1))
(= (Add v0 x) result)
```

Here `v0` is fresh. The original root fact stays in its original premise order.
Primitive expressions keep their normalized spelling, and global references
remain leaves. Global storage is lowered after this pass.

[`flatten_program`] applies this transformation to queries in commands,
including commands inside `fail`. [`flat_body`] flattens one rule's query. Both
are deterministic, so a rule's flat body can be recomputed from the rule.

## Lifting proofs

[`lift`] takes the rules of the program before flattening and a proof about the
flattened program, and rewrites it into a proof about the original program.
Only rule steps change. A step of a flattened rule has one premise for each
flat fact and binds the fresh variables. The lifted step has one premise for
each fact the rule was written with and binds only the rule's own variables.

The lifter keeps no record of the forward pass. A nested call's binding is
emitted before the fact that uses it, and that call's own nested bindings
before it. The lifter walks the original fact in the same order and takes the
next flat premise at each call that flattening replaced. Congruence with the
binding's proof puts the call back in place of its variable.

For the example, let `p` prove `v0 = Num(1)` and let `q` prove
`Add(v0, x) = result`. Symmetry turns `q` into `result = Add(v0, x)`.
Congruence with `p` at the first argument gives `result = Add(Num(1), x)`;
symmetry restores the source orientation. The proof uses existing evidence
for the child's existence.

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
