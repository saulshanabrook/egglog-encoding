The passes between a checking program and congruence lowering, and their lifters.

The checking program is the program proofs are checked against: resolved
source in [proof normal form](super::proof_normal_form). [`lower`] runs the
passes of [`PASSES`] over it, in order:

1. [Global lowering](crate::ast::remove_globals) turns each global binding
   into a row of a table, and each use of a global into a read of its row.
2. [Flattening](super::flatten) binds every nested call to a variable, so that
   each call is applied to variables and literals.
3. [Construct-into](super::construct_into) lets a `union` hold the
   constructor call it can build into its other operand.

[Congruence lowering](crate::congruence) takes the result, and
[provenance recording](super::provenance) instruments what it emits. Those
two change what a program is made of, so they are not passes over a resolved
program.

## Lifting

A proof is lifted through the passes last to first.
[`congruence_lifting`](super::congruence_lifting) turns the recorded firings
of the emitted program into proofs about the program congruence lowering took.
[`Lowered::lift`] then undoes the passes of [`lower`].

Each lifter is given the program before its pass and recomputes what the pass
made of a rule, so no pass keeps a record for its lifter. [`Lowered`] holds
those recomputed rules, top-level actions, and merges.

Flattening an action list and construct-into leave the conclusions of the
list as they were: the terms the actions build and the equalities they state
are the same. A proof needs no change for them. Only the position of a
conclusion in the action list changes, which [`Lowered`] maps back for
[`proof_origin`](super::proof_origin).
