# Recording derivations

The provenance pass takes an ordinary program with equality already lowered.
It does not inspect source rules or the congruence pass's origin information.
Its output is an executable program plus a description of each action list it
recorded: the rows a firing reads, the values it stores, and the rows it can
write.

Every table gains two evidence columns: the ID of the firing that wrote the
row, and the index of the write that did it. Writes are numbered across the
whole program, so the index also identifies the action list. A firing is one
run of an action list: a rule's actions for one match, a top-level command, or
a merge function for one collision. Each firing takes a fresh ID before its
actions run. After they run it adds one row to its action list's firing table:
the plain data values its query bound, the evidence of each row the query
matched, and the evidence of each row its actions looked up.

For example, suppose a firing `p` wrote `Edge(1) = 2` at write `4`, and a rule
copies `Edge(x) = y` into `Reach(x) = y` at write `6`. Its firing `q` writes
`Reach(1) = 2` with evidence `(q, 6)` and records `(1, 2, p, 4)`: the values of
`x` and `y`, and the matched edge. Reconstruction follows `(p, 4)` to explain
that edge. The same transformation applies when the tables happen to be
union-find parents or constructor views.

A firing row holds no table-assigned IDs. Where interpreting a firing depends
on comparing two of them, the firing records the outcome instead:

- A write whose key and value order the same two operands has two indices, one
  for each operand being the larger.
- A canonicalizing lookup that returns its argument unchanged is recorded as
  having found no row.

Constructor interning keeps the existing row's evidence on a hit. A merge whose
result is one of the colliding rows keeps that row's evidence, so deriving a
row again never changes it. A firing none of whose writes were kept still adds
its row, which no evidence then names.

These are derivations of table rows. Nothing in this pass assigns an equality
meaning to a parent table, a rebuilding rule, or a constructor view. The caller
keeps the source correspondence separately.

Some native primitives read tables internally. Container rebuilding exposes an
immutable trace of the evidence it read, which the firing stores alongside its
other dependencies. The trace captures the reads at execution time, before
later updates can replace the underlying rows.

Reconstruction follows evidence into an arena with dependencies before their
users. A write depends on the query's matches and on the lookups made before
it, so the writes of one firing can depend on each other. A lookup that found
no row needs no premise. Cycles, missing firings, and unknown action lists are
errors.

The extended egglog paper presents the core transformation `Q => H` to
`Q => H, fire_i(query variables)`. A firing row is that log entry extended with
the evidence of the rows the firing read, which gives reconstruction an index
into the log instead of a search. Recording and extraction costs must both be
measured.
