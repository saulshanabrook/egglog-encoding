The passes between a typechecked program and the commands an e-graph runs,
and their lifts.

[`PASSES`] lists every pass in order. Each is a [`Pass`]: a name, the first
[`Mode`] that runs it, a function that lowers a program, and a function that
lifts what proves a row back through it.

| Pass | First mode | Takes | Gives | Its lift |
| --- | --- | --- | --- | --- |
| [Global lowering](crate::ast::remove_globals) | native | globals | one table of globals per sort, read by the rules that mention them | [drops the reads](globals) from rule steps |
| [Flattening](flatten) | term encoding | nested calls | one table read per fact, one call per action | [restores nested premises](flatten::lift) in rule steps |
| [Construct-into](mod@construct_into) | term encoding | a `let` of a term, then a `union` with it | a `union` holding the call | nothing: no conclusion changes |
| [Congruence lowering](congruence) | term encoding | built-in equality | parent tables and the rules that maintain them | [turns derivations into proofs](congruence::lifting) |
| [Recording](provenance) | proofs | plain tables and rules | tables and rules that record each firing | [reads derivations](provenance::extraction) out of the e-graph |

## Lowering

An e-graph runs the next commands of its program by calling [`lower`], which
applies the passes of its mode in order.

The passes up to congruence lowering take and give typed commands, and build
them typed. Congruence lowering and recording write their commands as text,
so what they give is untyped. [`Program`] holds either form. [`lower`]
typechecks once, after the last pass, when that pass gives untyped commands.
The pass snapshot test also runs what every pass gives, to check that each
is a well-typed program on its own.

Under term encoding the passes take the checking program: the program proofs
are checked against, which is typechecked source in
[proof normal form](crate::proofs::proof_normal_form).

## Lifting

[`lift`] proves rows of the e-graph by undoing the passes last to first.
What proves the rows changes form on the way, as a program does on the way
down, and [`Proved`] holds each form:

- Recording gives the rows' evidence: the firing that wrote each row.
- Undoing recording gives a derivation of each row from other rows.
- Undoing congruence lowering gives a proof of each row, whose rule steps
  are about the program that pass took.
- Undoing construct-into, flattening, and global lowering leaves the same
  proofs, with their rule steps rewritten to be about the program each took.

A lift is given the rules of the program its pass took, so no pass keeps a
record for it. [`Lowered`] recomputes those rules from the checking program,
along with the top-level actions and merges congruence lowering took.

Flattening an action list and construct-into leave the conclusions of the
list as they were: the terms the actions build and the equalities they state
are the same. Only the position of a conclusion in the action list changes,
which [`Lowered`] maps back for [`proof_origin`](crate::proofs::proof_origin).

## Layout

Each pass has a folder here holding its transformation and its lift:
[`flatten`], [`mod@construct_into`], [`congruence`], and [`provenance`].
Global lowering predates this module and stays in
[`remove_globals`](crate::ast::remove_globals); [`globals`] holds its lift.

[`table_primitives`] and [`container_primitives`] implement the operations a
lowered program calls on its tables and containers.

[`crate::proofs`] holds the proof format, its builder, checker, and
simplifier, and the commands that ask for a proof.
