The passes between a typechecked program and the commands an e-graph runs,
and their lifters.

[`PASSES`] lists every pass in order. Each is a [`Pass`]: a name, the first
[`Mode`] that runs it, the transformation, and how proofs are lifted back
through it. An e-graph runs a program by calling [`lower`], which applies the
passes of its mode to each command in turn.

| Pass | First mode | Takes | Gives |
| --- | --- | --- | --- |
| [Global lowering](crate::ast::remove_globals) | native | globals | one table of globals per sort, read by the rules that mention them |
| [Flattening](flatten) | term encoding | nested calls | one table read per fact, one call per action |
| [Construct-into](mod@construct_into) | term encoding | a `let` of a term, then a `union` with it | a `union` holding the call |
| [Congruence lowering](congruence) | term encoding | built-in equality | parent tables and the rules that maintain them |
| [Recording](provenance) | proofs | plain tables and rules | tables and rules that record each firing |

The passes up to congruence lowering take and give a typed program.
Congruence lowering gives untyped commands, which recording instruments and
the e-graph then typechecks. [`Program`] holds either form.

Under term encoding the passes take the checking program: the program proofs
are checked against, which is typechecked source in
[proof normal form](crate::proofs::proof_normal_form).

## Lifting

A proof is lifted through the passes last to first, as each pass's [`Lift`]
says:

- Recording and congruence lowering are undone together.
  [`ProvenanceRegistry::lift`](provenance::registry::ProvenanceRegistry::lift)
  reads the recorded firings out of the e-graph, and
  [`congruence::lifting`] turns them into proofs about the program congruence
  lowering took.
- Construct-into changes no conclusion, so a proof needs no change for it.
- The lifters of flattening and global lowering rewrite the rule steps of
  those proofs. [`Lowered::lift`] runs them.

A lifter is given the rules of the program its pass took, so no pass keeps a
record for it. [`Lowered`] recomputes those rules from the checking program,
along with the top-level actions and merges congruence lowering took.

Flattening an action list and construct-into leave the conclusions of the
list as they were: the terms the actions build and the equalities they state
are the same. Only the position of a conclusion in the action list changes,
which [`Lowered`] maps back for [`proof_origin`](crate::proofs::proof_origin).

## Layout

Each pass has a module here holding its transformation and its lifter:
[`flatten`], [`mod@construct_into`], [`congruence`], and [`provenance`].
Global lowering predates this module and stays in
[`remove_globals`](crate::ast::remove_globals); [`globals`] holds its lifter.
