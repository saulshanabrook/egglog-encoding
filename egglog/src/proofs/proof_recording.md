# Recording derivations

The provenance pass takes an ordinary program with equality already lowered.
It does not inspect source rules or the congruence pass's origin information.
Its output is an executable program plus a registry describing its recorded
blocks and row schemas.

Each table gains an evidence column. A query reads the evidence of every row
it matches. An insertion records its block, effect position, resulting tuple,
and preceding read dependencies; the table stores the new record's ID.
Blocks use short IDs independent of the source rule's name. Long action
sequences share their preceding reads through dependency chains.
Constructor interning retains the existing row's evidence on a hit and records
an insertion only when its candidate is selected. A merge
records both colliding rows and its own reads. If its result selects an input,
it retains that input's evidence, keeping provenance stable once the data has
stabilized.

For example, suppose `Edge(1) = 2` has evidence `p`, and a rule copies
`Edge(x) = y` into `Reach(x) = y`. Its firing writes `Reach(1) = 2` with
evidence `q`. The record for `q` names that rule, the insertion in its head,
the tuple `(1, 2)`, and premise `p`. Reconstruction follows `p` to explain the
matched edge. The same transformation applies when the tables happen to be
union-find parents or constructor views.

These are derivations of table rows. Nothing in this pass assigns an equality
meaning to a parent table, a rebuilding rule, or a constructor view. The caller
keeps the source correspondence separately.

Some native primitives read tables internally. Container rebuilding exposes an
immutable trace of the evidence IDs it read. The recorder stores that trace
alongside ordinary query and action dependencies. The trace captures the reads
at execution time, before later updates can replace the underlying rows.

Reconstruction follows evidence IDs into an arena with dependencies before
their users. Missing optional reads and an interner's own insertion need no
premise. Other cycles, missing records, and unknown blocks are errors. A merge
record can omit its unchanged keys, which reconstruction recovers from a
colliding row.

The extended egglog paper presents the smaller core transformation
`Q => H` to `Q => H, fire_i(query variables)`. Direct row dependencies provide
an index into the derivations that this log would otherwise require searching.
They trade additional recording work for predictable extraction; recording and
extraction costs must therefore both be measured.
