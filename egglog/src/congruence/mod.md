# Lowering congruence

The congruence pass replaces implicit equality maintenance with ordinary tables,
rules, and schedules. Its input is a typed program whose globals are table
rows and whose queries and action lists are
[flat](crate::proofs::flatten). Its output contains no proof operations.

Clients that translate results back need to know what a generated command
does. Each command whose actions can establish an equality carries a tag
saying which: a source rule or top-level action ran, a function's merge ran,
one term got two parents or two e-classes, a parent link was compressed, or
some columns of a function's row were rebuilt. Tags name rules and functions
and number actions as the input program does.

Each fact of a query lowers to one fact, and each action to one action. A
lowered query therefore matches one row for each input fact that reads a
table, in order, and lowered actions make their writes in the order of the
input actions.

For each equality sort, a parent table maps a value to a smaller representative.
When two writes give the same key different parents, the merge keeps the
smaller parent and relates the displaced parent to it. Compression composes
two parent links. These are ordinary function merges and rule actions.

A source constructor becomes a table keyed by its arguments, with one output
holding its representative. Interning reuses an existing output or allocates
one for a missing key. A collision relates the two outputs through the parent
table. A `union` that holds a constructor call writes the call's row with the
other operand as its e-class, which allocates no intermediate value.

A table of global bindings is lowered as the custom function it is declared
as, keyed by the binding's name.

Rebuilding replaces affected arguments and outputs by representatives and
updates the corresponding rows. Indexes find occurrences of changed equality
values. Container columns use a native traversal to rebuild their elements;
custom function outputs retain their source merge behavior. Subsumption has
its own bookkeeping and maintenance rules.

The tables are rebuilt between source commands: every row holds
representatives, and every row marked for subsumption is subsumed. The
maintenance schedule runs compression and rebuilding until that holds. It
follows each run of a source schedule and each top-level action that can leave
rows to rebuild. Declarations and commands that only read are lowered without
it.

The table layouts, indexes, and function merges are implementation
optimizations of the extended egglog paper's explicit union-find translation.
Their semantics do not depend on proof mode.
