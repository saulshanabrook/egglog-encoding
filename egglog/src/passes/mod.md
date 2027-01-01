The passes between a typechecked program and the commands an e-graph runs,
and their lifts.

[`PASSES`] lists every [`Pass`] in order. Each has a first [`Mode`] that runs
it and a function that lowers a program. Each from [`FIRST_LIFTED`] on also
has a lift, which turns what proves a row of the program it gives into what
proves that row of the program it takes.

| Pass | First mode | Takes | Gives | Its lift |
| --- | --- | --- | --- | --- |
| [Proof normal form](proof_normal_form) | term encoding | queries as written | queries whose primitives the checker can evaluate | none |
| [Input lowering](input) | term encoding | `(input …)` commands | one action per row of each file | none |
| [Extract operands](extract_operands) | term encoding | operands an `extract` evaluates | a top-level `let` for each, before the `extract` | nothing: the checker counts those operands as top-level actions |
| [Global lowering](globals) | native | globals | one table of globals per sort, read by the rules that mention them | [drops the reads](globals) from rule steps |
| [Flattening](flatten) | term encoding | nested calls | one table read per fact, one call per action | [restores nested premises](flatten::lift) in rule steps |
| [Construct-into](mod@construct_into) | term encoding | a `let` of a term, then a `union` with it | a `union` holding the call | nothing: no conclusion changes |
| [Congruence lowering](congruence) | term encoding | built-in equality | parent tables and the rules that maintain them | [turns derivations into proofs](congruence::lifting) |
| [Recording](provenance) | proofs | plain tables and rules | tables and rules that record each firing | [reads derivations](provenance::extraction) out of the e-graph |

## Lowering

An e-graph runs the next commands of its program by calling [`lower`], which
applies the passes of its mode in order.

The passes up to congruence lowering take and give typed commands, and build
them typed. Congruence lowering and recording write their commands as text,
so what they give is untyped. [`Program`] holds either form, and a pass's
function takes and gives one of them. [`lower`] typechecks once, after the
last pass, when that pass gives untyped commands. The pass snapshot test also
runs what every pass gives, to check that each is a well-typed program on its
own.

The first two passes have no lift, so proofs are about the program they
give: the *checking program*, which the proof checker checks proofs against.
[`lower`] gives its next commands with the commands to execute.

## Lifting

[`lift`] proves rows of the e-graph by undoing the passes last to first, back
to the checking program. What proves the rows changes form on the way, as a
program does on the way down, and [`Proved`] holds each form:

- Recording gives the rows' evidence: the firing that wrote each row.
- Undoing recording gives a derivation of each row from other rows.
- Undoing congruence lowering gives a proof of each row, whose rule steps
  are about the program that pass took.
- Undoing construct-into, flattening, global lowering, and extract operands
  leaves the same proofs, with their rule steps rewritten to be about the
  program each took.

The passes before congruence lowering keep nothing for their lifts.
[`Lowered`] runs them again on the checking program, and gives a rule,
top-level action, or merge as any of them takes it. A top-level action has
one number in all of them: its index among the actions the checking program
runs at its top level, which are its top-level actions and the operands its
`extract`s evaluate. Recording keeps a
[registry](provenance::registry) on the e-graph, which its lift and
congruence lowering's read: the action lists it instrumented, and the tag
congruence lowering gave each.

Flattening an action list and construct-into leave the conclusions of the
list as they were: the terms the actions build and the equalities they state
are the same. Only the position of a conclusion in the action list changes,
which [`proof_origin`](crate::proofs::proof_origin) maps back.

## Layout

Each pass has a folder here holding its transformation and its lift:
[`proof_normal_form`], [`input`], [`extract_operands`], [`globals`],
[`flatten`], [`mod@construct_into`], [`congruence`], and [`provenance`].

[`table_primitives`] and [`container_primitives`] implement the operations a
lowered program calls on its tables and containers.

[`crate::proofs`] holds the proof format, its builder, checker, and
simplifier, and the commands that ask for a proof.
