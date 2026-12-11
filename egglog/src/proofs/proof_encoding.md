# Proofs through compiler passes

Proof mode compiles a program in four stages:

```text
source ── flatten ──> flat queries ── globals ──> table reads ── congruence ──> explicit tables
                           ^                                                        │
                           │                                                    provenance
                           │                                                        │
                           │                                                        v
source proof <── flatten lifter <────────────── congruence lifter <────────── derivation
```

One lifter undoes both global lowering and congruence lowering: it reads a
global's row as its class being equal to the term the global was defined as.

This follows the separation in the extended egglog paper: congruence lowering
produces an ordinary program, instrumentation records its derivations, and a
lifter interprets those derivations as source equalities. The congruence pass
runs independently when proofs are disabled.

- [`flatten`] separates nested function patterns and records their source
  positions. Its tree traversal is shared with the slotted encoding.
- Global lowering stores each global in a table for its sort and makes each
  rule read the globals it mentions in its query. Non-proof execution uses
  the same pass.
- [`crate::congruence`] replaces built-in equality maintenance with explicit
  parent tables, collisions, compression, and rebuilding. It emits no proofs.
- [`provenance`] instruments the resulting tables and rules. It records each
  firing of a rule, command, or merge with the rows it read, and marks every
  row with the firing that wrote it.
- [`congruence_provenance`] runs that instrumentation on the lowered program
  and keeps what the congruence pass says a firing of each action list means.
- [`congruence_lifting`] interprets the recorded derivations as proofs about
  the flattened program. Compression becomes transitivity, collisions become
  symmetry and transitivity, and rebuilding becomes congruence. Source actions
  and rules provide the remaining axioms, with their terms and substitutions
  reconstructed. [`flatten::lift`] restores the original nested premises.
- [`proof_extraction`] and the ground-query APIs return proofs in the existing
  format. The independent [`proof_checker`] checks them against the source.

Before these passes, [`proof_normal_form`] enforces the supported source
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
