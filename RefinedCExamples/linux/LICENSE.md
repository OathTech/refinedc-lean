# Licence of this directory

The files here are not all under the repository's BSD-3-Clause licence. They
come from the `linux/` folder of upstream RefinedC (commit `2e89846b`), whose
`linux/README.md` says: "Files in this folder are distributed under the GPL-2.0
license that can be found in LICENSE." That file, the Linux kernel's own
licence file for the GNU General Public License, version 2, is copied unchanged
as [docs/licenses/GPL-2.0.txt](../../docs/licenses/GPL-2.0.txt).

| Files | Terms | How this is known |
|---|---|---|
| `pkvm/early_alloc.c`, `pkvm/spinlock.c`, `pkvm/include/asm/page-def.h`, `pkvm/include/nvhe/spinlock.h`, `casestudies/early_alloc.c`, `casestudies/page_alloc_find_buddy.c` | GPL-2.0-only. Linux kernel sources (pKVM), annotated by the RefinedC authors; the annotations are rewritten in Lean syntax here | The `SPDX-License-Identifier: GPL-2.0-only` line and the copyright lines each file carries, kept as they are |
| `casestudies/pgtable.c` | GPL-2.0-only, by upstream's statement for the folder (upstream says "GPL-2.0"; the folder's `LICENSE` is the kernel's version-2-only text). Excerpted from Linux's `arch/arm64/kvm/hyp/pgtable.c`, which in the kernel carries "Copyright (C) 2020 Google LLC, Author: Will Deacon"; RefinedC's excerpt has no notice | No SPDX line of its own, here or upstream; the header comment of the copy says where it comes from |
| `pkvm/include/nvhe/types.h` | GPL-2.0-only, by upstream's statement for the folder | No notice of its own upstream. The header comment of the copy states the licence and its source |
| `*/*/generated_*.lean` | Printed by the C frontend from the sources above; each that holds code or a specification says so in the comment line after its "Generated from" line (`notice` in `../rc-project.toml`). The five one-line modules for functions without a specification have neither line | Generated; never edited by hand |
| `casestudies/page_alloc_find_buddy/page_alloc_def.lean`, `casestudies/pgtable/pgtable_lemmas.lean`, `pkvm/early_alloc/instances.lean`, `pkvm/spinlock/spinlock_def.lean`, `pkvm/spinlock/spinlock_proof.lean` | GPL-2.0-only, by upstream's statement for the folder. Hand-written Lean ports of upstream's Coq files of the same names under `linux/*/proofs/` | The upstream files carry no notice of their own. The header comment of each port says that it is a port of a file of upstream's `linux/` folder and carries that licence |
| `pkvm/spinlock/spinlock_addition.lean` | Written for this repository (BSD-3-Clause, the root `LICENSE`); a tactic used by the proof about `pkvm/spinlock.c` | No upstream counterpart |

Upstream's generated Coq for these sources is kept for comparison in
`tests/upstream-reference/linux/`, under the same terms; its README states
the same origin. The annotations were rewritten in Lean syntax, and the
proof files ported, in 2026.

See also [NOTICE.md](../../NOTICE.md).
