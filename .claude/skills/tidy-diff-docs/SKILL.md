---
name: tidy-diff-docs
description: Clean up documentation and code comments introduced by a diff before merging. Keeps reference material focused on the current contract and removes edit history, implementation details, and duplicate explanations from public docs. Use when reviewing a PR's documentation or when a reviewer asks to tidy docs and comments.
---

# Tidy diff docs

A doc comment is a contract for the *caller*: what the item does, what it
guarantees, what the caller must uphold, and what can go wrong. It is not the
place to narrate *how* the thing is implemented or how fast it is — that
information rots, duplicates the code, and buries the contract.

This skill trims the comments **added or changed by a diff** down to that
contract and removes restated text. It matches the repo rule:
keep documentation concise and avoid duplicate information.

Two guardrails:

- Scope edits to the diff. Do not rewrite untouched docs elsewhere.
- Never drop information the caller needs to use the item correctly.

## Process

1. Collect the changed documentation and comments: `git diff main...HEAD` (or
   the working / staged diff under review). Include Markdown and every added
   or modified comment: line forms `///`, `//!` and `//`, and block forms `/** … */`,
   `/*! … */` and `/* … */`, including multi-line spans.
2. For each one, apply the rules below.
3. Re-run `make nits` and the relevant tests. Intra-doc links such as
   `` [`Foo`] `` must still resolve after the edits.

## Match the document's purpose

Use [Diátaxis](https://diataxis.fr/) to distinguish tutorials, how-to guides,
reference, and explanation. For [reference documentation](https://diataxis.fr/reference/),
organize around the language or API: syntax, inputs, behavior, constraints,
and errors. Use neutral descriptions and compact examples. Link to explanation
or task-oriented guides instead of mixing them into the reference. Preserve
design reasoning in documents whose purpose is explanation.

## Strip these from public reference and doc comments

- **Invented terminology** — Reuse terms supplied by the user or established in
  existing code, documentation, or cited references. Do not coin new labels,
  acronyms, or synonyms for existing concepts. A term introduced by an earlier
  agent edit is not evidence of established usage; use a plain description when
  no established term exists.
- **Edit history** — AI-written docs often narrate the changes the agent just
  made, including changes relative to earlier versions of the same branch.
  Describe what exists now for a reader who knows none of that history. For
  example, replace "now uses the normal CLI" with the command and its behavior;
  keep historical comparisons for explicitly requested migration or release notes.
- **Allocation / memory strategy** — "no per-row allocation", "stays off the
  heap", "one allocation, often pooled", "never touches the heap".
- **Internal data structures** — "backed by a `SmallVec<[_; 8]>`", "wraps a
  `TaggedRowBuffer`", "would force a boxed `dyn Iterator`" — unless the type
  actually appears in the public signature the caller sees.
- **Performance micro-claims** — "the monomorphized fast path", "as cheap as
  a direct streaming scan", "measurably slows the scan".
- **Rationale for an internal design choice** — "We deliberately do not
  implement `IntoIterator` because …". If it is worth recording at all, it is
  a plain `//` comment next to the code, not public rustdoc.
- **Restatement of what is already documented nearby** — if the type's doc
  already says its rows are `(inputs, output)`, a method returning that type
  need not repeat the shape; if a parameter's meaning is obvious from its name
  and type, do not spell it out again.

## Also fix in the diff

- **Function-local imports.** Put every `use` at the top of the file, not
  inside a function body. An import in a function hides the dependency from
  the module's import list, and the next function that needs the item
  imports it again. A `mod tests` block imports at its own top.

- **Import aliases.** Do not rename an item where it is imported
  (`use crate::congruence::State as EqualityState;`): the reader then meets
  one item under two names. Use the item's own name. If two items would clash,
  give them distinct names where they are defined, or call a function through
  its module (`flatten::lift(..)`). Importing a trait for its methods with
  `as _` is not an alias.

## Keep these

- What the item does and the shape of what it returns.
- Preconditions, invariants the caller must uphold, and the error / panic
  conditions.
- Units, ordering, and edge-case behavior (empty input, duplicates, etc.).
- Intra-doc links to related items.
- Safety requirements on `unsafe` items.

## Examples (from upstream egglog PR #901)

Before:

```rust
/// Call `f` on each [`Enode`] of a constructor / relation table. Rows
/// stream in batches, so there is no whole-table copy and no per-row
/// allocation — it is as cheap as a direct streaming backend scan.
/// Errors with `WrongSubtype` if `name` is a function table. To stop
/// part way through, use [`Read::constructor_enodes_while`].
```

After:

```rust
/// Call `f` on each [`Enode`] of a constructor / relation table.
/// Errors with `WrongSubtype` if `name` is a function. To stop early,
/// use [`Read::constructor_enodes_while`].
```

Before:

```rust
/// One enode from [`Read::constructor_enodes`]. Columns are raw
/// [`Value`]s borrowed from the streaming scan buffer, so there is no
/// per-row allocation. (We deliberately do *not* implement
/// `IntoIterator`: expressing its associated `IntoIter` type would
/// force a boxed `dyn Iterator`, whose per-row virtual dispatch slows
/// the scan.)
```

After:

```rust
/// One enode from [`Read::constructor_enodes`]. Columns are raw
/// [`Value`]s borrowed for the duration of the callback; convert with
/// [`Core::value_to_base`].
```
