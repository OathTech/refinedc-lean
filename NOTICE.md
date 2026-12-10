# Notice

Copyright 2026 Oath Technologies. This repository is licensed under the BSD
3-Clause licence, the licence of RefinedC, from which most of it is derived; see
`LICENSE`. Material copied from elsewhere keeps its original licence and notices,
listed below. Nothing here relicenses third-party material.

RefinedC is the work of Michael Sammler, Rodolphe Lepigre, Robbert Krebbers,
Kayvan Memarian, Derek Dreyer and Deepak Garg (*RefinedC: Automating the
Foundational Verification of C Code with Refined Ownership Types*, PLDI 2021,
doi:10.1145/3453483.3454036) and of the contributors to its repository,
https://gitlab.mpi-sws.org/iris/refinedc, whose history at `2e89846b` also
names Fengmin Zhu, Ralf Jung, Kimaya Bedarkar, Alice Richter Lee, Lennard
Gäher, Simon Spies, Klaus Kraßnitzer, Laila Elbeheiry and Ike Mulder. Its
licence names the holder as "RefinedC developers and contributors", which is
the wording used below. This port is independent of them: they did not write
it and have not reviewed or endorsed it.

Where a directory holds files under other terms than the root licence, a
`LICENSE.md` in that directory says which files, and how that is known. A
generated Lean module that is checked in and holds code or a specification
printed from such a source says so in the comment line after its "Generated
from" line (the five one-line modules for functions without a specification
hold neither and have no such line).

## Material in this repository

| What | Where | Licence | Copyright holder and origin |
|---|---|---|---|
| The port: semantics, logic and typing rules in Lean, following RefinedC's Coq files module by module (`Caesium`, `Iris`, `Lithium`, `Typing`), with proof search, tactics, function adequacy and extensions written for the port to do what RefinedC's Coq automation and proofs do (`Search`, `Tactics`, `Adequacy`, `LeanSupport`; their READMEs say what has an upstream counterpart) | `RefinedC/Caesium`, `RefinedC/Iris`, `RefinedC/Lithium`, `RefinedC/Typing`, `RefinedC/Search`, `RefinedC/Tactics`, `RefinedC/Adequacy`, `RefinedC/LeanSupport`; each directory's `CORRESPONDENCE.md` or the file headers name the upstream modules | BSD-3-Clause: the root `LICENSE`, and [RefinedC's](docs/licenses/RefinedC-BSD.txt) for what is derived from it | Oath Technologies; the RefinedC developers and contributors (RefinedC at `2e89846b`) |
| RefinedC's C headers, with annotations in Lean | `RefinedC/include` | BSD-3-Clause | The RefinedC developers and contributors (`include/` and `examples/include/` at `2e89846b`); the header comment of each copy records it |
| RefinedC's examples and tutorials: C sources with annotations in Lean, side files ported from Coq, generated modules | `RefinedCExamples/examples`, `RefinedCExamples/tutorial`, `RefinedCExamples/extra`, `examples/project`, except the rows below | BSD-3-Clause | The RefinedC developers and contributors; Oath Technologies for the Lean ports and additions. The header comment of each copy records its source. `examples/scheduler/src/fdsched.c` and its headers are adapted from upstream's `examples/scheduler/` at `2e89846b`: the annotations are in Lean and the contracts are restated over a model. `examples/malloc1.c` is based, as its first lines say, on `src/malloc1.c` and `src/malloc1.h` of Alastair Reid's verifast-play (Copyright Alastair Reid 2020, BSD-3-Clause), with annotations by the RefinedC authors. `reverse.c`, `mutable_map.c`, `t08_tree.c` and `t11_tree_set.c` keep upstream's lines naming the developments they follow or were inspired by (Appel's `Verif_reverse`, VeriBetrFS, VeriFast's `sorted_bintree.c`) |
| Linux-derived examples and headers, their generated modules and their ported side files | `RefinedCExamples/linux`; see [its `LICENSE.md`](RefinedCExamples/linux/LICENSE.md) | GPL-2.0-only for the whole directory, the ported proof files included: upstream RefinedC says "GPL-2.0" for its `linux/` folder and ships the kernel's version-2-only text as that folder's `LICENSE`; several C files also carry that SPDX line. The one exception is `pkvm/spinlock/spinlock_addition.lean`, written here, under the root BSD-3-Clause licence. Text: [docs/licenses/GPL-2.0.txt](docs/licenses/GPL-2.0.txt), upstream's `linux/LICENSE` unchanged | The Linux kernel's contributors; the notices kept in the files name Google LLC (author Quentin Perret), Russell King and ARM Ltd. The copies carry the notices that RefinedC's copies carry; the kernel's own `arch/arm64/kvm/hyp/pgtable.c` and `nvhe/spinlock.h` also carry "Copyright (C) 2020 Google LLC, Author: Will Deacon" (and `spinlock.h` "Copyright (C) 2012 ARM Ltd."), which RefinedC's copies do not have. Annotations and Coq proof files by the RefinedC authors; Oath Technologies for the Lean ports. Through RefinedC's `linux/` at `2e89846b` |
| Hafnium memory-pool example and its generated modules | `RefinedCExamples/examples/mpool.c`, `RefinedCExamples/examples/mpool/generated_*.lean`; see [the directory's `LICENSE.md`](RefinedCExamples/examples/LICENSE.md) | Apache-2.0. Text: [docs/licenses/Apache-2.0.txt](docs/licenses/Apache-2.0.txt) | Copyright 2018 The Hafnium Authors. Annotations by the RefinedC authors. Through RefinedC's `examples/mpool.c` at `2e89846b` |
| The reduced memory pool and the spinlock example | `RefinedCExamples/examples/mpool_simpl.c`, `RefinedCExamples/examples/spinlock.c` and their generated modules and side files | BSD-3-Clause, as upstream labels them: upstream's `mpool.c` carries the Apache-2.0 header and these two files do not | The RefinedC developers and contributors (`examples/` at `2e89846b`). `spinlock.c` says of one function "Original version from Hafnium", and `mpool_simpl.c` is a reduction of the Hafnium memory pool; upstream gives neither a separate notice |
| libxml2 functions with annotations, and their generated modules | `RefinedCExamples/libxml2/surface/buffer_core.c`, `dict_hash.c` and their `generated_*.lean`; see [the directory's `LICENSE.md`](RefinedCExamples/libxml2/LICENSE.md) | libxml2's licence (MIT), and for `dict_hash.c` the separate notice of libxml2's `dict.c`. Text: [docs/licenses/libxml2-Copyright.txt](docs/licenses/libxml2-Copyright.txt) and the notices kept in the two sources | Copyright (C) 1998-2012 Daniel Veillard; Copyright (C) The Libxml2 Contributors. libxml2 v2.15.4 (`96498992`) |
| libxml2 client case study | `examples/libxml2`; see [its `LICENSE.md`](examples/libxml2/LICENSE.md) | BSD-3-Clause, except that `client/libxml2_contract.h` repeats five declarations from libxml2's headers (MIT, as above). The libxml2 tree it is checked against is not in the repository, and the modules generated from it are not checked in | Oath Technologies; libxml2 as above |
| Upstream RefinedC's generated Coq, kept for comparison | `tests/upstream-reference` | BSD-3-Clause, as RefinedC's output from its own sources, except: the files under `linux/` were generated from the sources of RefinedC's `linux/` folder and are GPL-2.0-only like them (upstream writes them into that folder, all of which it places under the GPL), and those under `examples/mpool/` were generated from the Apache-2.0 `mpool.c` (Copyright 2018 The Hafnium Authors) and are labelled as the Lean modules generated from it are; the directory's README says so | The RefinedC developers and contributors; generated at `2e89846b` |
| The C frontend: RefinedC's OCaml frontend in Lean | `frontend/RefinedCFrontend`, `frontend/CaesiumHarness`, `frontend/tests`; the file headers name the OCaml modules (`ail_to_coq.ml`, `coq_pp.ml`, `rc_annot.ml` and others) | BSD-3-Clause | Oath Technologies; the RefinedC developers and contributors (`frontend/` at `2e89846b`). Some files cite the Cerberus sources they agree with (`ocaml_implementation.ml`, `*.lem`); Cerberus is a dependency, below |
| Lean transcriptions of parts of OCaml 4.14.2's standard library and runtime, which fix the frontend's output text and order | `frontend/RefinedCFrontend/OCaml/Format.lean` and `Hashtbl.lean`; see [the directory's `LICENSE.md`](frontend/RefinedCFrontend/OCaml/LICENSE.md). They are part of the frontend tool and are not imported by the `RefinedC` library. `Escape.lean`, in the same directory, implements the documented behaviour of `String.escaped` without transcribing OCaml text and is under the root licence | LGPL-2.1 with the OCaml linking exception, the terms of the OCaml sources they transcribe; each file's header says so. Text: [docs/licenses/OCaml-LICENSE.txt](docs/licenses/OCaml-LICENSE.txt) | Copyright 1996 Institut National de Recherche en Informatique et en Automatique: `stdlib/format.ml` (Pierre Weis), `stdlib/hashtbl.ml` and `runtime/hash.c` (Xavier Leroy); Oath Technologies for the Lean text |
| Lean counterparts of definitions, lemmas and tactics that RefinedC uses from std++, Iris and Coq's standard library | Mostly within `RefinedC/Caesium`, `RefinedC/Lithium`, `RefinedC/Typing`, `RefinedC/Tactics`, with a few in `RefinedC/Iris`, `RefinedC/Search`, the frontend and the examples' side files; `RefinedC/Caesium/COUNTERPART-DICTIONARY.md` lists them, and file comments cite the source of each | BSD-3-Clause (the root `LICENSE`). The cited sources: std++ and Iris, BSD-3-Clause, whose notices are shipped: [docs/licenses/stdpp-LICENSE.txt](docs/licenses/stdpp-LICENSE.txt), [docs/licenses/Iris-LICENSE-CODE.txt](docs/licenses/Iris-LICENSE-CODE.txt); Coq's standard library, LGPL-2.1-only. The files cite these sources for statements and behaviour and do not say that source text was copied | Oath Technologies. Cited: the std++ developers and contributors, the Iris developers and contributors, the Coq/Rocq development team (Inria, CNRS and contributors) |
| Counterparts that follow the algorithms of the Rocq/Coq implementation | Parts of `RefinedC/Search` (the discrimination net, `Net.lean`) and of `RefinedC/Tactics` (counterparts of Coq's built-in tactics and proof search); file comments cite the OCaml source of each | BSD-3-Clause (the root `LICENSE`). The cited source is the OCaml implementation of Rocq (rocq-core 9.1.0), LGPL-2.1-only. Text: [docs/licenses/Rocq-LICENSE.txt](docs/licenses/Rocq-LICENSE.txt). These files follow its algorithms and cite it in comments; two functions, `Trie.skipArg` and `Trie.lookup` in `Net.lean`, follow the structure of `tactics/dn.ml` closely, and `pathOf` more loosely. Whether any of these files needs Rocq's label is an open question for legal review | Oath Technologies. Cited: the Coq/Rocq development team (Inria, CNRS and contributors) |
| Everything else: tests, scripts, documentation | `RefinedCTest`, `tests/cli`, `tests/features`, `examples/scheduler-parameters`, `examples/tree-model`, `scripts`, `docs` | BSD-3-Clause | Oath Technologies |

## How the Lean text was produced

Most of the Lean text that follows RefinedC's Coq and OCaml files was produced
by an AI system (Claude) under human direction, following those upstream files.
The table above names Oath Technologies beside the upstream authors for such
files.

## Dependencies, not copied into the repository

These are fetched at pinned revisions (`lake-manifest.json`,
`frontend/lake-manifest.json`) and keep the
licence in their own source trees. A build links against them; no file of
theirs is in the committed tree.

| What | Where it is fetched to | Licence | Origin |
|---|---|---|---|
| Mathlib | `.lake/packages/mathlib` | Apache-2.0 | The Mathlib community, `leanprover-community/mathlib4` |
| iris-lean | `.lake/packages/iris` | Apache-2.0 | `leanprover-community/iris-lean` |
| Batteries, Aesop, Qq (quote4), Plausible, ProofWidgets, import-graph, LeanSearchClient | `.lake/packages/{batteries,aesop,Qq,plausible,proofwidgets,importGraph,LeanSearchClient}` | Apache-2.0 | `leanprover-community`; transitive requirements |
| lean4-cli | `.lake/packages/Cli` | MIT | `leanprover/lean4-cli`; a transitive requirement |
| Lean 4 toolchain | Installed by `elan` from `lean-toolchain` | Apache-2.0 | `leanprover/lean4` |
| cerberus-lean: Cerberus's C frontend in Lean, with the Cabs producer and the C runtime headers | `.lake/packages/CerberusLean`, at the repository root (the frontend only) | BSD-2-Clause for Cerberus; its `THIRD_PARTY_FILES.md` lists files under other terms | Cerberus, copyright (c) 2011-2022 Kayvan Memarian, Victor B. F. Gomes, Justus Matthiesen, Peter Sewell and others (see its `LICENSE`); the Lean port at the revision pinned in `frontend/lake-manifest.json` |
| LemLib | `.lake/packages/LemLib`, at the repository root (the frontend only) | The licences in its `LICENSE` file | Lem, (c) 2010-2026 Dominic Mulligan, Kathryn E. Gray, Scott Owens, Peter Sewell, Thomas Tuerk and contributors; `OathTech/lem-lean` |

## Licence texts

`docs/licenses/` holds the texts referred to above. The
[RefinedC BSD notice](docs/licenses/RefinedC-BSD.txt), the
[libxml2 copyright and licence](docs/licenses/libxml2-Copyright.txt),
[OCaml's licence file](docs/licenses/OCaml-LICENSE.txt),
[std++'s `LICENSE`](docs/licenses/stdpp-LICENSE.txt) (at `c3186aad`),
[Iris's `LICENSE-CODE`](docs/licenses/Iris-LICENSE-CODE.txt) (at `b3495ef9`,
the revisions RefinedC `2e89846b` builds against) and
[Rocq's `LICENSE`](docs/licenses/Rocq-LICENSE.txt) (rocq-core 9.1.0, the
LGPL version 2.1) are copied unchanged from the upstream sources. The [GPL-2.0 text](docs/licenses/GPL-2.0.txt) is
RefinedC's `linux/LICENSE` at `2e89846b`, copied unchanged: the Linux kernel's own licence file for the GPL
version 2 (its SPDX header lines, then the GNU General Public License, version 2), which is the file upstream's
`linux/README.md` points to. The
[Apache-2.0 text](docs/licenses/Apache-2.0.txt) is the standard Apache License,
Version 2.0.

An earlier, unpublished Coq verification of libxml2 with RefinedC (`RefinedCLibxml2`,
cited at its commit `c6abac5d`), from which the libxml2 side files here are ported, is
Oath Technologies' own work; it is not part of this repository, and the ports are under
the root licence.
