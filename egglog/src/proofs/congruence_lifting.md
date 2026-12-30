# Lifting derivations to source proofs

A provenance derivation explains a row in the program produced by congruence
lowering. [`lift`] takes the derivations together with the program congruence
lowering took, which [`Lowered`](super::pipeline::Lowered) recomputes from the
checking program, and returns a proof of each derived row about that program.

The congruence pass tags each action list it generates with the operation it
performs, and lifting interprets a row by the tag of the action list that
wrote it. Only this stage assigns source-equality meanings to generated
operations:

| Lowered operation | Source proof |
| --- | --- |
| Parent compression | Transitivity of the two parent premises |
| Parent or constructor collision | Symmetry and transitivity through the shared endpoint |
| Rebuilding a view | Congruence for changed children, with transitivity for a changed representative |
| Container rebuilding | Element congruence followed by container normalization |
| Source rule or action | The source conclusion under the recorded premises and reads |
| Source function merge | The source merge evaluated on the two colliding rows |

A tag names its rule or function, or numbers its top-level action. The lifter
finds that item in the source program and reads the head, merge expression, or
action from there.

For example, compression derives `UF(a, c)` from `UF(a, b)` and `UF(b, c)`.
Provenance explains this as an ordinary rule firing with two premises. The
lifter interprets those premises as `a = b` and `b = c`, then uses transitivity
to prove `a = c`. Equality reasoning enters here, after reconstruction.

Derivations arrive with dependencies before their users, so lifting is one
pass: each row's proof is built from the proofs of the rows its firing read.
It never repairs a missing dependency by consulting a newer row in a mutable
table. Proofs are shared; repeated references reuse the same proof.

A rule's premises determine its substitution. Its query is flat: each fact
that reads a table matched one row, in order. A variable no row holds takes
its term from a fact that equates it with another variable or computes it.
The head is flat too, and is replayed action by action, using recorded
constructor reads to connect written terms to the representatives used during
execution. Multiple conclusions of the same firing share this replay.
Primitive validators recover source values, including container term forms
whose element order differs from their runtime layout.

A rule reads each global it mentions with one query fact, which binds a
variable to the global's row. That row proves the global's class equals the
term the global was defined as. The lifter binds the variable to that term,
states the rule's facts and head over it, and uses the row to connect it to
the class the firing matched. Source positions survive through lifting so
extensions such as the slotted encoding can translate the resulting proof
again.

The result is a proof about the program congruence lowering took: each rule
step has one premise for each fact of the lowered rule.
[`Lowered::lift`](super::pipeline::Lowered::lift) then undoes the passes
before congruence lowering, which restores the rule's nested patterns and its
uses of globals. The resulting certificate mentions source rules and equality
steps; it does not mention parent tables, provenance IDs, or maintenance
rules.
