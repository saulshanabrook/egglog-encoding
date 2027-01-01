# Proofs through compiler passes

Proof mode compiles a program in stages, and lifts a proof back through them:

```text
source ── globals ──> table reads ── flatten ──> flat program ── construct-into ──> lowering input ── congruence ──> explicit tables ── recording ──> recorded firings
                                                                                                                                                               │
                                                                                                                                                               v
source proof <── globals lift <── flatten lift <────────────────────────────────────────────────── congruence lift <── derivations <────────────── extraction
```

[`crate::passes`] lists the passes, each with its lift, and
[`crate::passes::lift`] undoes them last to first. Construct-into changes no
conclusion, so its lift does nothing. Not drawn is the first of these passes,
which binds the operands an `extract` evaluates in actions of their own: its
lift does nothing either.

This follows the separation in the extended egglog paper: congruence lowering
produces an ordinary program, instrumentation records its derivations, and a
lifter interprets those derivations as source equalities. The congruence pass
runs independently when proofs are disabled.

- Global lowering stores each global in a table for its sort and makes each
  rule read the globals it mentions in its query. Non-proof execution uses
  the same pass. [`crate::passes::globals::lift`] drops those reads from a
  proof.
- [`crate::passes::flatten`] binds nested calls in queries and action lists
  to variables. Its tree traversal is shared with the slotted encoding.
  [`crate::passes::flatten::lift`] restores the nested premises.
- [`mod@crate::passes::construct_into`] lets a `union` hold the constructor
  call it can build into its other operand's e-class.
- [`crate::passes::congruence`] replaces built-in equality maintenance with
  explicit parent tables, collisions, compression, and rebuilding. It emits
  no proofs.
- [`crate::passes::provenance`] instruments the resulting tables and rules.
  It records each firing of a rule, command, or merge with the rows it read,
  and marks every row with the firing that wrote it. Its
  [registry](crate::passes::provenance::registry) keeps what the congruence
  pass says a firing of each action list means.
- [`crate::passes::provenance::extraction`] reads the recorded firings back
  out of the e-graph as derivations: which action list fired on which rows.
- [`crate::passes::congruence::lifting`] interprets those derivations
  as proofs about the program congruence lowering took. Compression becomes
  transitivity, collisions become symmetry and transitivity, and rebuilding
  becomes congruence. Source actions and rules provide the remaining axioms,
  with their terms and substitutions reconstructed.
- [`proof_extraction`] and the ground-query APIs return proofs in the existing
  format. The independent [`proof_checker`] checks them against the source.

Before these passes, [`proof_normal_form`](crate::passes::proof_normal_form) enforces the supported source
fragment and normalizes queries. The checker uses that same normalized source
program. This step remains necessary: unsupported primitive uses or mismatched
normalization cannot be repaired by recording more provenance.

The paper's core instrumentation logs each firing's query-variable substitution
and searches that log during reconstruction. This implementation logs one row
per firing as well, and adds to it the firings that wrote the rows it read.
Those references avoid searching for an alternative firing during extraction;
they are evidence about the lowered program, not encoded symmetry or congruence
proofs. Native function
merges, global bindings, containers, and command scopes require the additional
correspondence described in the pass guides.
