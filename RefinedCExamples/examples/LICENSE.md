# Licence of this directory

The files here are upstream RefinedC's examples (commit `2e89846b`,
BSD-3-Clause, copyright the RefinedC developers and contributors:
[docs/licenses/RefinedC-BSD.txt](../../docs/licenses/RefinedC-BSD.txt)) with
their annotations and side files in Lean, under the repository's BSD-3-Clause
licence, with one exception.

| Files | Terms | How this is known |
|---|---|---|
| `mpool.c` | Apache License 2.0, copyright 2018 The Hafnium Authors; annotated by the RefinedC authors, the annotations rewritten in Lean syntax here. Text: [docs/licenses/Apache-2.0.txt](../../docs/licenses/Apache-2.0.txt) | The licence header the file carries, upstream and here, kept as it is. The comment above it records what was changed |
| `mpool/generated_*.lean` | Printed by the C frontend from `mpool.c`; each says so in the comment line after its "Generated from" line (`notice` in `../rc-project.toml`) | Generated; never edited by hand |

`mpool_simpl.c` and `spinlock.c` are BSD-3-Clause, copyright the RefinedC
developers and contributors, as upstream labels them: upstream's `mpool.c`
carries the Apache-2.0 header and these two files do not. `spinlock.c` says
of one function "Original version from Hafnium", and `mpool_simpl.c` is a
reduction of the Hafnium memory pool. `malloc1.c` is based, as its first
lines say, on Alastair Reid's verifast-play (Copyright Alastair Reid 2020,
BSD-3-Clause).

Upstream's generated Coq for `mpool.c` is kept for comparison in
`tests/upstream-reference/examples/mpool/`, under the same Apache-2.0 terms.

See also [NOTICE.md](../../NOTICE.md).
