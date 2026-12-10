# Licence of this directory

The C sources here are taken from libxml2 v2.15.4 (`96498992`) and keep
libxml2's terms, not the repository's BSD-3-Clause licence. libxml2's
`Copyright` file is copied unchanged in
[docs/licenses/libxml2-Copyright.txt](../../docs/licenses/libxml2-Copyright.txt).

| Files | Terms | How this is known |
|---|---|---|
| `surface/buffer_core.c` | libxml2's licence (MIT): Copyright (C) 1998-2012 Daniel Veillard, Copyright (C) The Libxml2 Contributors. Function bodies from `buf.c`, with RefinedC annotations added | The file header and the copy of libxml2's `Copyright` text the file carries |
| `surface/dict_hash.c` | The notice of libxml2's `dict.c`, which libxml2's `Copyright` file names as a file with its own notice: Copyright (C) 2003-2012 Daniel Veillard, a permission notice in ISC style. Function bodies from `dict.c`, and the hash macros `HASH_ROL`, `HASH_ROR`, `HASH_INIT`, `HASH_UPDATE` and `HASH_FINISH` of `include/private/dict.h`, which is under libxml2's general MIT terms as in the row above, with RefinedC annotations added | The notice the file carries, kept as it is |
| `surface/*/generated_*.lean` | Printed by the C frontend from the sources above; each says so in the comment line after its "Generated from" line (`notice` in `../rc-project.toml`) | Generated; never edited by hand |
| The other `.lean` files under `surface/*/` | Models, rules and tactics for the proofs, ported from this project's earlier, unpublished Coq verification of libxml2 with RefinedC (`RefinedCLibxml2`, cited at its commit `c6abac5d`). That development is Oath Technologies' own work and is not part of this repository; the ports are under BSD-3-Clause, the root `LICENSE` | Their header comments and `surface/SIDEFILES.md`, which names the Coq file each follows |

See also [NOTICE.md](../../NOTICE.md).
