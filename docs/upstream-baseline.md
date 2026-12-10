# The upstream baseline — RefinedC's own outcome on its 57 example sources

The current per-proof record is [`RefinedCExamples/PROOFS.tsv`](../RefinedCExamples/PROOFS.tsv), computed from the tree
by `scripts/reports/proof-table.py`; its counts replace the Lean figures of this document. As of 2026-12-01: 257 of
upstream's 296 theorems are built, 205 of them by upstream's script with upstream's holes and contract. Rows below
that the table contradicts are stale, among them the scheduler's "0 of 20" (its 20 proofs are built, as
re-verifications) and `paper_example_2_2`'s "0 of 1" (built, with `RefinedC.Lithium.Multiset`).

2026-12-02: `scripts/upstream/baseline.sh`, which this document names as its method and regeneration command, was removed; the figures below are historical and are not regenerated.

This is a baseline measured on 2026-10-27, not the present state. Upstream's side of it (what RefinedC's own
pipeline does with its 57 example sources) does not change while the pinned upstream revision stays the same. The
Lean side records how this port stood then: for which proofs build now, see `RefinedCExamples.lean` and
`scripts/reports/corpus-open-stops.tsv`, and for what is open before release, the
[release punch list](PUBLIC-ALPHA.md). A later Lean measurement and its comparison limits are in
[CORPUS-REFRESH](dev/history/CORPUS-REFRESH.md). The rows below have not been relabelled as fresh measurements.

The tables keep the vocabulary of the development that produced them. Run, checkpoint and review numbers, dated notes
under `docs/`, the obligations register, probe scripts and modules named `CaesiumReadout.*` belong to the
[original development](dev/EXTRACTION.md) and are not in this repository.

Upstream's own outcome on each of its example
sources, measured once in the pinned switch. Everything downstream — the Lean annotation and side-file status, the Lean
outcome, the first blocking capability (R6's second half) — is measured against this table. Measured 2026-10-27.

Upstream: RefinedC at `2e89846baeaa7f65cbe17e3ae7297a8ed5b4feca` (`deps/refinedc`, master of 2026-09-11), its switch
`deps/refinedc/_opam` (Rocq 9.1.0; rocq-iris `dev.2026-09-10.3.b3495ef9`; rocq-stdpp `dev.2026-09-09.1.c3186aad`;
cerberus-lib at `f11e6b335a687c1b77539f7e5695607d09dfc3ea`, the Makefile's `builddep-pins`), its built frontend
`deps/refinedc/_build/default/frontend/main.exe`, its theories compiled under
`deps/refinedc/_build/default/theories/{caesium,lithium,typing}` with the switch's `coqc`. Nothing under `deps/` was
written (`git -C deps/refinedc status` clean before and after).

## The question and the answer

For each of RefinedC's 57 example sources: does RefinedC's own pipeline verify it — the frontend accepts the annotated C,
and every generated file (`generated_code.v`, `generated_spec.v`, one `generated_proof_<f>.v` per non-inlined function
definition) plus the source's side files compile under `coqc` against the pinned, compiled theories?

**All 57 sources pass upstream's build.** The frontend accepts every source; the generated files of every source equal the
oracle `tests/upstream-reference/<source>/` byte for byte; all 493 files compile (57 code, 57 spec, 348 proof files, 31 side
files), none with a warning. Of the 348 proof files, 296 carry a theorem (`Lemma type_<f>`) and all 296 compile — 291
by Lithium's automation, 5 by a manual proof from a side file (`rc::manual_proof`); 15 are `rc::trust_me` bodies and 37
are unannotated bodies, for which the frontend prints a comment and no theorem. Three sources end with no theorem at
all: `examples/flags` (its one function trusted, `// FIXME automation`), `linux/casestudies/page_alloc` (7 trusted, 18
unannotated, no theorem; its side file admits 5 definitions and 3 lemmas) and `tutorial/quicksort_exercise` (the
exercise, unannotated; `quicksort_solution` is the solved version). Side files assume beyond the theories in three
sources: `page_alloc_def.v` (8 `Admitted`), the scheduler's `axioms.v` (4 `Axiom`) and the Lithium tutorial's
`lithium_tutorial.v` (14 `Axiom`, a toy language). Total wall time 911 s, one source at a time, one `coqc` at a time;
the slowest file 29 s (`mpool_alloc_contiguous_no_fallback`).

So the upstream baseline is: 57 sources accepted, 296 theorems proved, 15 trusted and 37 unannotated bodies; a Lean result
on a source is compared to that source's row, never to "57 verified".

## The sources

The 57 are the upstream Makefile's `C_SRC` (`deps/refinedc/Makefile`: `examples/*.c`, `examples/VerifyThis2021/*.c`,
`tutorial/*.c`, `tutorial/VerifyThis/*.c`, `linux/casestudies/*.c`, `linux/pkvm/*.c`, `examples/scheduler/src/fdsched.c`),
the set the oracle's directories mirror; the script checks the two lists agree and stops when they do not. Upstream's
tree holds 62 C files: `frontend/stubs.c`, which is part of its frontend, and 61 others; the four of those it leaves out, recorded rather than guessed: `examples/scheduler/src/io.c` and
`examples/scheduler/src/main.c` (the scheduler's unannotated harness, no `rc::` line) and `linux/no_proofs/list.c` and
`linux/no_proofs/pgtable.c` (a directory with no `dune` and no `proofs/`, outside every build rule; that `pgtable.c`
carries three `rc::` lines but upstream never runs it). Two Coq-only theories sit beside the sources and are not
sources: `tutorial/adequacy/adequacy.v` (upstream's adequacy statement over `spinlock`, `latch`, `t03_list`,
`t04_alloc`, `t05_main`) and `tutorial/lithium/*.v` (the Lithium tutorial theory `lithium.tutorial`); neither is run
here. Upstream's own gate is its CI (`.gitlab-ci.yml`: `MAKE_TARGET all_with_examples`, i.e. `make generate_all` then
`dune build` of every theory in the tree, with `DENY_WARNINGS=1`), which builds exactly these 57 plus the two theories.

Project file and headers: one `rc-project.toml` at upstream's root governs every source (`coq_root = "refinedc"`,
`no_build = true`, `[cpp] include = ["include", "examples/include", "linux/pkvm/include", "examples/scheduler/include"]`,
`use_rc_include = false`); the sources also include headers by paths relative to themselves (`examples/btree.h`,
`tutorial/{list,talloc,talloc_internal}.h`, `../talloc.h` from `tutorial/VerifyThis/`, `../examples/include/spinlock.h`
from `linux/casestudies/`, `../include/read_specs.h` and `../../include/refinedc_malloc.h` from the scheduler), so the
scratch project copies every header of upstream's `include/`, `examples/`, `tutorial/` and `linux/` trees at its path.
Side files: the oracle carries none (it holds the generated files only), so every side file comes from the upstream tree at
the same path, `deps/refinedc/<dir>/proofs/<base>/<file>.v`; the table names them per source (31 in all). Nine sources
require another source's theory (`refinedc.examples.spinlock`: `lock`, `mpool`, `paper_example_2_1`, `paper_example_2_2`,
`talk_demo_alloc`, `talk_demo_alloc_full`, `linux/casestudies/page_alloc`, `tutorial/t04_alloc`, `tutorial/t05_main`), so
`examples/spinlock` runs first and its compiled directory is on their `coqc` path.

## Method

`scripts/upstream/baseline.sh`, per source, in a fresh scratch project `.tmp/upstream-baseline/<source>/` mirroring upstream's
layout (the C file at its relative path, the headers, the side files, `rc-project.toml`, an empty `_CoqProject`):

1. the frontend, `main.exe check <source>.c` from the scratch root with `CERB_INSTALL_PREFIX=deps/refinedc/_opam` and
   `CERB_RUNTIME=deps/refinedc/_opam/lib/cerberus-lib/runtime` (upstream's own recipe, Makefile `%.c.gen` =
   `refinedc check $<`; the recipe of the earlier Coq verification of libxml2); it writes
   `<dir>/proofs/<base>/{generated_code.v, generated_spec.v, generated_proof_<f>.v, dune, proof_files}` and the Coq module
   is `refinedc.<dir>.<base>`;
2. the oracle: the generated files compared byte for byte with `tests/upstream-reference/<source>/`;
3. `coqc`: the switch's `coqc -q -Q theories/caesium caesium -Q theories/lithium lithium -Q theories/typing
   refinedc.typing [-Q <dependency's generated directory> refinedc.examples.spinlock] -Q <generated directory>
   refinedc.<dir>.<base> -w -notation-incompatible-prefix -w -redundant-canonical-projection` (the generated `dune`'s
   flags, upstream's two notation-warning suppressions, nothing else) on every `.v` of the generated directory in the
   order `coqdep -sort` gives — code, spec, side files, proofs; per file the exit code, the time and the first error
   line (RefinedC's own stop report — `Cannot solve side condition`, `Type system got stuck`, a shelved goal — when
   there is one, else Coq's first `Error` with its `File … line` location) are recorded; a failing code, spec or side
   file stops the source (what requires it cannot compile).

Each process runs through `cap` (`CAPPED_MEM_MAX=16G`) with a 1200 s timeout; `free -g` is read before each source and
the run waits while fewer than 40 GB are available; exit 137 or a KILLED banner is a failure. The difference from the
upstream's build: dune's parallel build is replaced by one `coqc` at a time in dependency order, with the same flags; the
upstream's `DENY_WARNINGS` is not needed because no file printed a warning (checked over every log). The frontend printed
diagnostics for one source only: `linux/casestudies/pgtable`, three lines "a function call potentially introduces
non-determinism" at `pgtable.c:83:12` and `112:12` (twice); every other frontend log is empty.

Records (ephemeral, rebuilt by the command below): `.tmp/upstream-baseline/<source>/_baseline/{frontend.log, coqdep.err,
<file>.log, files.tsv, summary.tsv}`; the table is rendered from the `summary.tsv` records.

## Column key

- **functions**: function definitions in the generated code (`Definition impl_<f>`), the translation unit's — the
  headers' included, so `refinedc.h`'s inlined `copy_alloc_id` counts one in every unit that includes it, which is why
  most rows read one more than their proof files; `rc::inlined` functions get no proof file.
- **frontend**: `OK` (exit 0, the files generated) or the refusal with its exit code.
- **proof files: theorems / trusted / skipped**: the `generated_proof_<f>.v` count, then how many carry a theorem
  (`Lemma type_<f>`, a manual proof included), how many are `rc::trust_me` bodies (the frontend's comment "Let's skip
  that, you seem to have some faith.", no theorem), how many are unannotated bodies ("You were too lazy to even write a
  spec for this function.", no theorem).
- **theorems compiled**: theorem files that compiled, of the theorem files.
- **first failure**: the first file that did not compile, with its first error line; empty when every file compiled.
- **wall s**: the source's wall time, frontend and every `coqc` included.
- **notes**: the verdict ("upstream build passes" = the frontend accepted the source and every file compiled, what the
  upstream's CI checks; `NO THEOREM` when no proof file carries one; the trusted and unannotated counts), the side files
  taken from the upstream tree, the manual proofs, the oracle verdict when not identical, the cross-source requirement, and
  what the side files assume (their `Admitted` and `Axiom` tokens outside comments).

## The table

`scripts/upstream/baseline.sh --table`, from the run of 2026-10-27 (the records of the run before it, same day, gave the
same outcome for every source and file; the wall times are this box's):

| # | source | functions | frontend | proof files: theorems / trusted / skipped | theorems compiled | first failure (file: first error line) | wall s | notes |
|---|---|---|---|---|---|---|---|---|
| 1 | `examples/spinlock` | 5 | OK | 5: 5 / 0 / 0 | 5 / 5 |  | 9.9 | upstream build passes; side files from the upstream tree: spinlock_def.v,spinlock_proof.v; 1 manual proof(s) |
| 2 | `examples/binary_search` | 6 | OK | 5: 5 / 0 / 0 | 5 / 5 |  | 16.6 | upstream build passes; side files from the upstream tree: binary_search_extra.v |
| 3 | `examples/btree` | 12 | OK | 11: 6 / 4 / 1 | 6 / 6 |  | 25.0 | upstream build passes, 4 trusted, 1 unannotated; side files from the upstream tree: btree_extra.v,btree_learn.v |
| 4 | `examples/container_of` | 1 | OK | 1: 1 / 0 / 0 | 1 / 1 |  | 2.9 | upstream build passes |
| 5 | `examples/flags` | 1 | OK | 1: 0 / 1 / 0 | 0 / 0 |  | 1.7 | upstream build passes, NO THEOREM, 1 trusted |
| 6 | `examples/intptr` | 17 | OK | 16: 16 / 0 / 0 | 16 / 16 |  | 25.0 | upstream build passes |
| 7 | `examples/latch` | 2 | OK | 2: 2 / 0 / 0 | 2 / 2 |  | 4.5 | upstream build passes; side files from the upstream tree: latch_def.v |
| 8 | `examples/lock` | 7 | OK | 6: 6 / 0 / 0 | 6 / 6 |  | 12.7 | upstream build passes; requires refinedc.examples.spinlock |
| 9 | `examples/malloc1` | 4 | OK | 3: 3 / 0 / 0 | 3 / 3 |  | 8.6 | upstream build passes |
| 10 | `examples/mpool` | 11 | OK | 10: 10 / 0 / 0 | 10 / 10 |  | 73.9 | upstream build passes; requires refinedc.examples.spinlock |
| 11 | `examples/mpool_simpl` | 5 | OK | 4: 4 / 0 / 0 | 4 / 4 |  | 8.0 | upstream build passes |
| 12 | `examples/mutable_map` | 11 | OK | 10: 10 / 0 / 0 | 10 / 10 |  | 56.6 | upstream build passes; side files from the upstream tree: mutable_map_extra.v |
| 13 | `examples/ocaml_runtime` | 2 | OK | 1: 1 / 0 / 0 | 1 / 1 |  | 3.5 | upstream build passes |
| 14 | `examples/paper_example_2_1` | 7 | OK | 6: 6 / 0 / 0 | 6 / 6 |  | 10.5 | upstream build passes; requires refinedc.examples.spinlock |
| 15 | `examples/paper_example_2_2` | 2 | OK | 1: 1 / 0 / 0 | 1 / 1 |  | 5.8 | upstream build passes; requires refinedc.examples.spinlock |
| 16 | `examples/pointers` | 9 | OK | 8: 8 / 0 / 0 | 8 / 8 |  | 10.5 | upstream build passes |
| 17 | `examples/queue` | 7 | OK | 6: 6 / 0 / 0 | 6 / 6 |  | 13.5 | upstream build passes |
| 18 | `examples/quick_sort` | 2 | OK | 2: 2 / 0 / 0 | 2 / 2 |  | 20.8 | upstream build passes; side files from the upstream tree: quick_sort_lemmas.v |
| 19 | `examples/reverse` | 9 | OK | 8: 8 / 0 / 0 | 8 / 8 |  | 16.7 | upstream build passes |
| 20 | `examples/scheduler/src/fdsched` | 22 | OK | 22: 20 / 0 / 2 | 20 / 20 |  | 99.7 | upstream build passes, 2 unannotated; side files from the upstream tree: axioms.v,basic_definitions.v,fdsched_extra.v,message_extra.v,misc_lemmas.v,priority_extra.v,scheduler_extra.v; side files assume: axioms.v: 4 Axiom |
| 21 | `examples/shift` | 2 | OK | 2: 2 / 0 / 0 | 2 / 2 |  | 3.6 | upstream build passes |
| 22 | `examples/simple_union` | 4 | OK | 3: 3 / 0 / 0 | 3 / 3 |  | 6.2 | upstream build passes |
| 23 | `examples/tagged_ptr` | 7 | OK | 6: 6 / 0 / 0 | 6 / 6 |  | 12.4 | upstream build passes; side files from the upstream tree: tagged_ptr_extra.v |
| 24 | `examples/talk_demo1` | 5 | OK | 4: 2 / 0 / 2 | 2 / 2 |  | 4.3 | upstream build passes, 2 unannotated |
| 25 | `examples/talk_demo2` | 5 | OK | 4: 3 / 0 / 1 | 3 / 3 |  | 5.7 | upstream build passes, 1 unannotated |
| 26 | `examples/talk_demo3` | 5 | OK | 4: 3 / 0 / 1 | 3 / 3 |  | 5.8 | upstream build passes, 1 unannotated |
| 27 | `examples/talk_demo_alloc` | 3 | OK | 2: 2 / 0 / 0 | 2 / 2 |  | 5.3 | upstream build passes; requires refinedc.examples.spinlock |
| 28 | `examples/talk_demo_alloc_full` | 9 | OK | 8: 8 / 0 / 0 | 8 / 8 |  | 16.7 | upstream build passes; requires refinedc.examples.spinlock |
| 29 | `examples/tests` | 27 | OK | 25: 24 / 1 / 0 | 24 / 24 |  | 28.3 | upstream build passes, 1 trusted |
| 30 | `examples/VerifyThis2021/challenge1` | 2 | OK | 2: 2 / 0 / 0 | 2 / 2 |  | 33.5 | upstream build passes; side files from the upstream tree: challenge1_lemmas.v |
| 31 | `examples/VerifyThis2021/challenge2` | 5 | OK | 4: 4 / 0 / 0 | 4 / 4 |  | 16.9 | upstream build passes; side files from the upstream tree: defs.v |
| 32 | `examples/wrapping_add` | 2 | OK | 1: 1 / 0 / 0 | 1 / 1 |  | 5.3 | upstream build passes; side files from the upstream tree: wrapping_def.v,wrapping_rules.v |
| 33 | `linux/casestudies/early_alloc` | 5 | OK | 5: 2 / 0 / 3 | 2 / 2 |  | 8.3 | upstream build passes, 3 unannotated |
| 34 | `linux/casestudies/page_alloc` | 26 | OK | 25: 0 / 7 / 18 | 0 / 0 |  | 6.6 | upstream build passes, NO THEOREM, 7 trusted, 18 unannotated; side files from the upstream tree: page_alloc_def.v; requires refinedc.examples.spinlock; side files assume: page_alloc_def.v: 8 Admitted |
| 35 | `linux/casestudies/page_alloc_find_buddy` | 4 | OK | 3: 1 / 0 / 2 | 1 / 1 |  | 8.4 | upstream build passes, 2 unannotated; side files from the upstream tree: page_alloc_def.v |
| 36 | `linux/casestudies/pgtable` | 12 | OK | 11: 11 / 0 / 0 | 11 / 11 |  | 45.3 | upstream build passes; side files from the upstream tree: pgtable_lemmas.v |
| 37 | `linux/pkvm/early_alloc` | 5 | OK | 4: 4 / 0 / 0 | 4 / 4 |  | 12.8 | upstream build passes; side files from the upstream tree: instances.v |
| 38 | `linux/pkvm/spinlock` | 3 | OK | 3: 3 / 0 / 0 | 3 / 3 |  | 24.1 | upstream build passes; side files from the upstream tree: spinlock_def.v,spinlock_proof.v; 3 manual proof(s) |
| 39 | `tutorial/lithium` | 2 | OK | 1: 1 / 0 / 0 | 1 / 1 |  | 4.1 | upstream build passes; side files from the upstream tree: lithium_tutorial.v; 1 manual proof(s); side files assume: lithium_tutorial.v: 14 Axiom |
| 40 | `tutorial/quicksort_exercise` | 3 | OK | 3: 0 / 0 / 3 | 0 / 0 |  | 1.9 | upstream build passes, NO THEOREM, 3 unannotated |
| 41 | `tutorial/quicksort_solution` | 3 | OK | 3: 3 / 0 / 0 | 3 / 3 |  | 8.9 | upstream build passes; side files from the upstream tree: list_proofs.v |
| 42 | `tutorial/t00_intro` | 2 | OK | 1: 1 / 0 / 0 | 1 / 1 |  | 8.4 | upstream build passes; side files from the upstream tree: binary_search_defs.v |
| 43 | `tutorial/t01_basic` | 11 | OK | 10: 10 / 0 / 0 | 10 / 10 |  | 12.7 | upstream build passes |
| 44 | `tutorial/t02_evars` | 7 | OK | 6: 5 / 1 / 0 | 5 / 5 |  | 5.9 | upstream build passes, 1 trusted |
| 45 | `tutorial/t03_list` | 13 | OK | 12: 12 / 0 / 0 | 12 / 12 |  | 26.6 | upstream build passes |
| 46 | `tutorial/t04_alloc` | 6 | OK | 5: 5 / 0 / 0 | 5 / 5 |  | 15.9 | upstream build passes; requires refinedc.examples.spinlock |
| 47 | `tutorial/t05_main` | 2 | OK | 2: 2 / 0 / 0 | 2 / 2 |  | 4.5 | upstream build passes; requires refinedc.examples.spinlock |
| 48 | `tutorial/t06_struct` | 9 | OK | 9: 9 / 0 / 0 | 9 / 9 |  | 13.7 | upstream build passes |
| 49 | `tutorial/t07_arrays` | 4 | OK | 3: 3 / 0 / 0 | 3 / 3 |  | 13.3 | upstream build passes; side files from the upstream tree: t07_arrays_extra.v |
| 50 | `tutorial/t08_tree` | 18 | OK | 17: 17 / 0 / 0 | 17 / 17 |  | 36.9 | upstream build passes; side files from the upstream tree: t08_tree_extra.v |
| 51 | `tutorial/t09_switch` | 5 | OK | 4: 4 / 0 / 0 | 4 / 4 |  | 13.4 | upstream build passes |
| 52 | `tutorial/t10_loops` | 2 | OK | 1: 1 / 0 / 0 | 1 / 1 |  | 3.5 | upstream build passes |
| 53 | `tutorial/t11_tree_set` | 12 | OK | 11: 11 / 0 / 0 | 11 / 11 |  | 36.8 | upstream build passes |
| 54 | `tutorial/VerifyThis/t01_refinements` | 6 | OK | 5: 3 / 1 / 1 | 3 / 3 |  | 9.4 | upstream build passes, 1 trusted, 1 unannotated |
| 55 | `tutorial/VerifyThis/t02_ownership` | 5 | OK | 4: 3 / 0 / 1 | 3 / 3 |  | 6.7 | upstream build passes, 1 unannotated |
| 56 | `tutorial/VerifyThis/t03_ownership_and_refinements` | 3 | OK | 2: 2 / 0 / 0 | 2 / 2 |  | 5.4 | upstream build passes |
| 57 | `tutorial/VerifyThis/t04_loops` | 6 | OK | 5: 3 / 0 / 2 | 3 / 3 |  | 7.3 | upstream build passes, 2 unannotated |

Totals: 57 of 57 sources run, 57 with the upstream build passing, 0 frontend refusals; files compiled 493, failed or skipped 0; theorem files 296 of 296 compiled; wall time 911.2 s.

## The bodies without a theorem, by name, and what upstream itself says about them

- `examples/btree`: trusted `free_btree_nodes`, `btree_find`, `btree_make_root`, `btree_insert` (each `[[rc::trust_me]] //
  FIXME`), skipped `insert_br` (`[[rc::skip]] // FIXME`); four of its `rc::tactics` blocks are marked `// FIXME` too.
- `examples/flags`: `sum` trusted, `// FIXME automation` — the source proves nothing.
- `examples/tests`: `test_case_printing` trusted (a test of the frontend's printing of case distinctions, upstream's
  comment says so).
- `tutorial/t02_evars`: `evar_create` trusted on purpose (the tutorial: "comment out this line" to see the error);
  `tutorial/VerifyThis/t01_refinements`: `avg_2` trusted on purpose likewise, `avg_1` unannotated.
- `tutorial/quicksort_exercise`: `append`, `partition`, `quicksort` unannotated — the exercise; `quicksort_solution`
  proves all three.
- `examples/talk_demo1`: `append`, `test` unannotated; `talk_demo2`, `talk_demo3`, `tutorial/VerifyThis/t02_ownership`:
  `test` unannotated; `tutorial/VerifyThis/t04_loops`: `reverse_1`, `append_loop_1` unannotated (the tutorial's first
  attempts, the `_2` versions proved).
- `linux/casestudies/early_alloc`: `hyp_early_alloc_page`, `hyp_early_alloc_nr_pages`, `hyp_early_alloc_init` unannotated
  (`linux/pkvm/early_alloc`, the later version, proves its four).
- `linux/casestudies/page_alloc`: trusted `list_add`, `list_del_init`, `list_empty`, `hyp_phys_to_page`,
  `hyp_page_to_phys`, `__find_buddy`, `__hyp_attach_page`; the other 18 unannotated; `page_alloc_def.v` admits the
  definitions `hyp_phys_to_page`, `hyp_page_to_phys`, `hyp_page_to_virt`, `list_node`, `find_buddy` and the lemmas
  `find_buddy_neq`, `simplify_goal_place_find_buddy_lt`, `simplify_goal_place_find_buddy_gt`. The source's many
  `// TODO` lines name the frontend's gaps at the time (the comma operator, pointer arithmetic on `void *`).
- `linux/casestudies/page_alloc_find_buddy`: `__find_buddy` proved; `hyp_virt_to_phys`, `hyp_phys_to_virt` unannotated;
  its own `page_alloc_def.v` admits nothing.
- `examples/scheduler/src/fdsched`: `npfp_dispatch`, `fds_run` unannotated; `axioms.v` declares `curr_read_index`,
  `is_errno`, `message_identify_type_coq`, `msg_type_bounded` as axioms.
- Manual proofs (`rc::manual_proof`, the generated file's theorem is `refine <lemma>` from the side file):
  `examples/spinlock` `sl_init` (`spinlock_proof.v`), `linux/pkvm/spinlock` `hyp_spin_lock_init`, `hyp_spin_lock`,
  `hyp_spin_unlock` (`spinlock_proof.v`), `tutorial/lithium` `lithium_test` (`lithium_tutorial.v`, whose 14 `Axiom`s are
  the tutorial's toy language and its rules).
- `examples/VerifyThis2021/challenge2`: `defs.v` contains an `Admitted` inside a commented-out lemma; the scan counts
  tokens outside comments, so it is not counted.

## The Lean columns (R6, second half) — the upstream theorems closed in Lean, by source

Remediation plan R6's second half and R5's measure (`[AGENT 2026-10-28]`): for each of the 57 sources, whether it is in
the consumer assembly (`RefinedC/`: 14 sources, the Lean-annotated corpus `RefinedCExamples/` printed and
scheduled), the number of its theorem-bearing upstream proof files (the `theorems` figure of the table above), how many of
them are Lean theorems today — a printed `generated_proof_<f>.lean` closed by the kernel through the consumer's own script
(`scripts/reports/corpus-sweep.py`'s `closed`: exit 0 and an empty log) — and, for a function not closed or a source not in the
consumer, the first blocking capability in one phrase. The baseline row set is the landed state (`main` d3b76b2b, the
sweep of 2026-10-28 on it: 57 of 72 scheduled modules closed, 55 upstream theorems plus the consumer's two demonstrations;
the 9 stopped and 6 not elaborating by their genuine stops, the command budget's seven named by the measurement — a budget is never a stop). "Not scheduled" names what a source outside the consumer
needs first: every source needs a Lean-annotated copy (its annotations' holes rewritten in Lean syntax by hand, as the 16
copies under `examples-lean/` were) and, where it has side files, their port; a capability known missing is named where
one is known. A theorem count here is upstream theorems closed out of 296, never a refusal or trace count. The **kind** column is the three kinds of result on a source (`AGENTS.md`, "Checks and claims", `[USER 2026-10-30]`, 094c9f52): `1`, closed as upstream closes it (upstream's own side files ported like for like, or none); `2`, closed with additions (a
lemma, hint or instance beyond upstream's, in a `<src>_addition.lean` beside the ported side file, the addition itself the
witness of the limit it covers); `—`, nothing closed; a row with both kinds would read `1 (n), 2 (m)`. The figure of record
counts kind 1; kind 2 is reported beside it, never summed into it. Rows naming additions are kind 2; the original baseline made no addition on
the corpus. `Lean support (n)` [AGENT 2026-11-25, for the owner to rule on] marks proofs that run upstream's generated script but close a hole or a side condition with Lean-native automation where upstream uses Coq's (a hole's `set_solver` written as `simp_all <;> omega`, a shared lemma of `RefinedC.LeanSupport`): not kind 1, reported beside it and never summed into it.

| # | source | consumer | upstream theorems | Lean theorems | kind | first blocking capability (a function not closed, or why not scheduled) |
|---|---|---|---|---|---|---|
| 1 | `examples/spinlock` | yes | 5 | 5 | 1 | — |
| 2 | `examples/binary_search` | yes | 5 | 3 | 1 | `compare_int`, `safe_exit`, `xmalloc` close (the side file `binary_search_extra.v` ported like for like, its instance binder `Transitive R` an explicit premise); `binary_search`, `test`: their `rc::tactics` holes name stdpp's `revert select` and ssreflect's `destruct …; [ … |]`/`do 4 (…)`, which have no front in the port — the holes stop at the name (O4.9b, the sweep's class `hole-no-front`), the class holding past a budget: without the holes both time out in the type-system loop at 200000 (`transform`/`whnf`) and reach the holes' side conditions at 2000000 (39 s each; the review's cuts) |
| 3 | `examples/btree` | yes | 6 | 4 | 1 | at the baseline 0: the spec module stopped at `TypeMono btree_t_rec := by solve_type_proper` (the recursive typedef through `tyexists`/`array_p`/`struct`: `f_equiv'` at the command budget in `isDefEq`, O4.1e), its six proof modules unable to elaborate; **R5 feature 4 closed the spec** (2.2 s) and four theorems — `free_btree`, `new_btree`, `safe_exit`, `xmalloc`. Open: `btree_member`: through the type system to its side conditions, whose `rc::tactics` holes name the side file's unported `btree_invariant` lemmas (`btree_invariant_in_keys_not_None`, `btree_invariant_in_range_child`, `btree_invariant_lookup_child`: `btree_extra.v:263–453`, the NOT PORTED list) and a `liRw [list_insert_id ‹_›]` meeting no `<[i := x]>` in its goal — the side-file port its closure (feature 1's shape); `key_index`: `split_blocks` with the host's `unknown free variable` on its loop invariant (O4.8f, class 3) |
| 4 | `examples/container_of` | yes | 1 | 1 | 1 | — |
| 5 | `examples/flags` | yes | 0 | 0 | — | no theorem in the upstream (`sum` trusted); scheduled at batch 1: its spec module (the inlined `Flags` record and `nat_encodes_flags` in Lean) elaborates |
| 6 | `examples/intptr` | yes | 16 | 16 | 1 | — (`pointer_to_integer_comp_det`, `roundtrip_and_read2`, `roundtrip_and_read_past_the_end_copy_alloc_id` under their recipe's declaration-scoped `maxHeartbeats 400000`, P5; `min_ptr_val2`'s hole `bif decide …`, the counterparts' rendering of upstream's `?` notation, after the Prop `if` left it at a side condition over `Bool.rec`) |
| 7 | `examples/latch` | yes | 2 | 2 | 1 | — |
| 8 | `examples/lock` | yes | 6 | 6 | 1 | — (`increment` under its recipe's `maxHeartbeats 400000`; requires `spinlock`, in the consumer) |
| 9 | `examples/malloc1` | yes | 3 | 2 | 1 | `slab_free` closes; `slab_init` under its recipe's `maxHeartbeats 600000` (P5); `slab_alloc`: the type system at `s->chunk = s->chunk + s->entry_size` — `li.subsume (x_2 +ₗ ↑entry_size ◁ₗ bytewise (fun x => True) (ly_offset (ly_with_align (x * entry_size) entry_size) …)) … (x_2 +ₗ ↑entry_size ◁ₗ uninit (ly_with_align ((x - 1) * entry_size) entry_size))`, the `bytewise` of the chunk's remainder against the `uninit` of the new layout, which no instance of the port's search closes (upstream's `bytes.v` subsumptions over `ly_size`/`ly_offset` equalities; the mechanism not isolated in this batch) |
| 10 | `examples/mpool` | yes | 10 | 7 | 1 | `mpool_alloc`, `mpool_free`, `mpool_init`, `mpool_init_with_fallback` close, `mpool_init_from` and `mpool_alloc_contiguous` under their recipe's `maxHeartbeats 600000` (P5); `mpool_fini` under its recipe's `maxHeartbeats 3000000` (the corpus's largest figure, flagged in the batch record: stops at 1600000 and below, closes at 2000000 and 3000000); `mpool_add_chunk`: a heartbeat stop at 200000 in the sweep (`tactic execution`), past the budget `Cannot solve side condition … n = n + (Z.quot (0 * ↑entry_size) ↑entry_size).toNat` — the dictionary's `Z.mul` counterpart: core's `Int.mul` recurses on its second argument, so `0 * ↑entry_size` with a variable is stuck at every transparency where Coq's `Z.mul 0 _ ≡ 0` reduces by its first-argument match and `rewrite Nat.add_0_r` closes the goal by conversion (O4.22, the probe `scripts/probes/breadth_batch2_mpool.v` p5; the review's F2); `mpool_alloc_no_fallback`, `mpool_alloc_contiguous_no_fallback`: their holes name `etrans`, `nia`, `destruct` and lithium `base.v`'s unmirrored `Z_distr_mul_sub_1`/`mul_le_mono_r_1`, which have no front, but their first stop is not established — without the holes the former hits a `simp` nested timeout in the type-system loop at 200000 and the latter the 900 s process timeout with or without them (the review's cuts) |
| 11 | `examples/mpool_simpl` | yes | 4 | 4 | 1 | — |
| 12 | `examples/mutable_map` | yes | 10 | 6 + 1 with additions | 1 (6), 2 (1) | **Policy A1:** `fsm_slot_for_key` stops without its addition at `Z.quot key ↑(n' + 1) ≤ max_int size_t`. `mutable_map_addition.alignment_quot_upper` closes that added side condition (kind 2); this is an alignment-side-condition stop, separately reported, not an upstream automation regression. At the baseline 4: `fsm_insert`, `fsm_remove` at class 3 `Unknown identifier fsm_invariant_insert`/`fsm_invariant_delete` (the side file's unported lemmas, named by the `rc::lemmas` holes) behind the command budget, `fsm_get` at the return's existential with the map invariant (O4.8d); **R5 feature 1 closed the three** (the side file's `fsm_invariant_*` lemmas ported, `length_filter_insert` at the insert spelling, each under its recipe's declaration-scoped budget). Open: `fsm_probe`: the loop re-entry's `li.exist` with the equation `(rotate_nat_add … offset items.length + 1) % items.length = rotate_nat_add … x.1 items.length` at `Nat`, which no `SimplAndUnsafe` instance matches — the port's `simpl_rotate_nat_add_next_Unsafe` (`RefinedC/Lithium/simpl_instances.lean`) is upstream's, over `Z.rem` at `Int`, and the equation reaches the search at `Nat`'s `%` (the normalisation's spelling); unchanged with `can_solve_hook := naive_solve` registered (R5 feature 2: it was read as O4.8d's hook-decided class before, which it is not); `fsm_init`: the loop's `li.subsume` of the `struct_item` element in block #1; `fsm_realloc_if_necessary`: the recursion bound inside `split_blocks` (O4.8e) |
| 13 | `examples/ocaml_runtime` | yes | 1 | 1 | 1 | — (`client` under its recipe's `maxHeartbeats 2000000`, the corpus's largest figure: stops at 1200000 and below, closes at 1600000 and 2000000 — P5, flagged in the batch record; its hole upstream's `Z.land_ones`/`Z.mod_divide`/`etrans` step on the port's lemmas) |
| 14 | `examples/paper_example_2_1` | yes | 6 | 6 | 1 | — |
| 15 | `examples/paper_example_2_2` | yes (code) | 1 | 0 | — | capability gap: the spec names stdpp's `gmultiset nat` with its singleton `{[+n+]}`, disjoint union `⊎` and `multiset_solver`, none of which has a counterpart (`RefinedC/Caesium/COUNTERPART-DICTIONARY.md`: neither Lean core nor iris-lean has a finite multiset) — the spec module does not elaborate (`unknown: gmultiset`), the code module does (kernel-equal); `free`'s hole `all: multiset_solver.` would stop at the name too |
| 16 | `examples/pointers` | yes | 8 | 6 | 1 | `ptr_id_test`: the frozen counterparts' `of_expr` on the call's non-literal argument list; `ptrs2`: the kernel's timeout on the finished term, a runaway — R7's two stops on the example project's copy, the same on the corpus copy (O4.16, `RefinedC/Tactics/STATUS.md`) |
| 17 | `examples/queue` | yes | 6 | 6 | 1 | — |
| 18 | `examples/quick_sort` | yes | 2 | 0 | — | scheduled at batch 3 (`[AGENT 2026-10-30]`): the side file `quick_sort_lemmas.v` ported like for like (`quick_sort_lemmas.lean`: the interval and range definitions with their instances at upstream's costs, the lemmas with Lean proofs, the four `Ltac`s as Lean tactics of upstream's control flow; the natmap section NOT PORTED — proof tooling of `sorted_qsort`, which has a Lean proof by the segment permutation). Two transcription gaps of the Lithium port found and fixed native-first here (`refined_solver` not unfolding `Ne`, the dictionary's spelling of Coq's `≠` notation; `normalize.v:38`'s `list_insert_insert_eq` registered over `List.set` instead of the insert spelling — the probe `scripts/probes/breadth_batch3_quick_sort.v` p4/p5, p7; the witnesses `CaesiumReadout/AutomationTests.lean` §`quick_sort_normalisation`). Both theorems stop at the frozen `eauto` counterpart's domain (O4.26): `qsort` at the default budget (`unsupported capability: eauto: a core hint on x'_3.Perm es …` — the side file's `solve_perm_by_trans`); `partition` a budget stop at 200000 (`simp`'s nested timeout at `transform`, 19–29 s) and at 2000000 (83 s) the same refusal on the `range_forall_extend` hole's `eauto` over an `∀`-hypothesis |
| 19 | `examples/reverse` | yes | 8 | 7 | 1 (5), Lean support (3) | measured 2026-11-25 (`lake build`): `init`, `push`, `pop`, `forward`, `test` close as upstream closes them (`test` was already closing; the earlier count of 4 was stale); `member_rec` and `member` run upstream's generated script with their hole, upstream's `all: try set_solver.`, in the port's fronts (`liAllGoals (liTry set_solver)`) since 2026-11-26: the `set_solver` counterpart (`RefinedC/Tactics/SetSolver.lean`) is Lean-native automation under upstream's name, not stdpp's algorithm (until then the hole read `simp_all <;> omega`; the contract is unchanged); `reverse` closes with no per-function lemma through the reversal equation of `RefinedC.LeanSupport.List`, Lean support that upstream does not have |
| 20 | `examples/scheduler/src/fdsched` | no | 20 | 0 | — | not scheduled by ruling (`[USER 2026-10-31]`): its side file `axioms.v` declares four `Axiom`s — `curr_read_index : nat → iProp Σ` and `is_errno : Z → iProp Σ` (abstract Iris predicates the specs of `read_specs.h` and the C file's annotations name), `message_identify_type_coq : packet_ID → nat` and `msg_type_bounded` (a bound on it) — which a built package may not carry (the trust rules' declared-axiom gate); the candidate route is opaque constants carrying their stated properties, never axioms, and it waits for a mechanism designed and reviewed as such (`docs/OBLIGATIONS.md` O4.27); the twenty theorems stay in the denominator 296; the other six side files (1,243 lines) and the 26 tactics items unported until then |
| 21 | `examples/shift` | yes | 2 | 2 | 1 | — (`div_two`'s hole upstream's `by rewrite Z.shiftr_div_pow2` on the port's `Z.shiftr_eq_div_pow`) |
| 22 | `examples/simple_union` | yes | 3 | 3 | 1 | — |
| 23 | `examples/tagged_ptr` | yes | 6 | 4 | 1 | `is_aligned`, `test`, `untag`, `untag2` close (the side file `tagged_ptr_extra.v` ported like for like, its three bit lemmas proved over the port's `testbit_*` tooling; `untag`/`untag2` after the `case` counterpart's fix — the pair-typed parameter under a persistent premise, O4.18); `tag_of`, `tag`: after their rewrite holes the solver leaves `r_1 ≤ max_int u8` (under `r_1 < ↑8`) and `0 ≤ r.snd ∧ r.snd < 1 ≪ bits_per_int u64` (under the alloc bounds `min_alloc_start ≤ r.snd`, `r.snd + ↑8 ≤ max_alloc_end`) — the `lia` counterpart's preprocessing on the dictionary's `Z.pow` (`max_int`'s and `max_alloc_end`'s), where upstream's `lia` evaluates the ground power after `unfold_common_defs` (O4.20; the review's F3) |
| 24 | `examples/talk_demo1` | yes | 2 | 2 | 1 | — (the two theorems are `refinedc_malloc.h`'s `xmalloc` and `safe_exit`; `append`, `test` unannotated) |
| 25 | `examples/talk_demo2` | yes | 3 | 3 | 1 | — |
| 26 | `examples/talk_demo3` | yes | 3 | 3 | 1 | — (its `list_t` the corpus's first multi-binder `∃ₜ`; the notation's inner levels fixed at batch 1, `RefinedC/Typing/Exist.lean`) |
| 27 | `examples/talk_demo_alloc` | yes | 2 | 1 | 1 | `alloc`: `Cannot solve side condition … a - n ≤ (byte_layout a).ly_size` — the `autorewrite` counterpart's match (instances transparency) cannot rewrite the spec module's own `byte_layout` where upstream's `normalize_goal` rewrites `ly_size_ly_set_size` through it by conversion (O4.14 (a), `RefinedC/Tactics/STATUS.md`; the mechanism restated at the review's F2) |
| 28 | `examples/talk_demo_alloc_full` | yes | 8 | 6 | 1 | `alloc_1`, `alloc_2_alt`: the type system at the `Uninit` return's `li.exist` over `(byte_layout x_2).ly_size = (byte_layout x.1ₗ).ly_size + …`, the same `autorewrite` counterpart limit (O4.14 (a)) |
| 29 | `examples/tests` | yes | 24 | 21 | 1 | `test_fn_params`: the statement does not elaborate — the parameter `spec : Unit → FnParams GF` lives in `Type 1` against `typed_function {A : Type}`, a universe-monomorphic transcription of upstream's floating universe (O4.15, deferrable by ruling); `test1`, `test_bits`: `(deterministic) timeout at whnf` inside `split_blocks`' intro loop (`liRSplitBlocksIntro`, after the wand intro), unchanged at 1000000 heartbeats — the site named, the owner open (O4.17; the review's F3) |
| 30 | `examples/VerifyThis2021/challenge1` | yes | 2 | 0 | — | scheduled at batch 3 (`[AGENT 2026-10-30]`): the spec module elaborates with the side file's definitions and 16 of its lemmas ported (`challenge1_lemmas.lean`; the heavy list-combinatorics lemmas NOT PORTED, its header); `next`: as printed a parse error at its `destruct i` hole (O4.9b, `hole-no-front`); with the holes cut it reaches, past a budget (2000000), the side condition `next_partial_swap s (i + 1).toNat (j.toNat - 1) (<[j.toNat := y]><[i.toNat := y_1]>Acur) A` its holes 5/7 address (`apply: NPSStep …`, `swap_intro`, no front) — once the side file's `simpl_next_start_Unsafe` instance resolves the loop's existential, which it does when ported; `permut`: a parse error at `destruct ps => //` (O4.9b); the holes cut, the side condition `[].Nodup` at the `size == 0` return, which upstream closes through its `rc::lemmas`-style hole `apply: perms_no_dup` (NOT PORTED: `side-lemma-unported`; upstream's `solve_goal` fails on `NoDup []` too, the probe `scripts/probes/breadth_batch3_challenge1.v`), and past it `A.length = x'.length` at `copy_array`, hole 6's goal (`revert select …`, no front) |
| 31 | `examples/VerifyThis2021/challenge2` | yes | 4 | 4 | 1 | — (batch 3, `[AGENT 2026-10-30]`: the side file `defs.v` ported like for like — its first 147 lines `t08_tree_extra.v`'s up to the constructors' names and two proofs, batch 2's port with the tutorial's `leaf`/`node` kept, then the `list_tree_eq` family and its `SimplAnd` instance; `dll_to_bst_rec` under its recipe's `maxHeartbeats 600000`) |
| 32 | `examples/wrapping_add` | yes | 1 | 1 | 1 | — |
| 33 | `linux/casestudies/early_alloc` | yes | 2 | 1 | 1 | `hyp_early_alloc_page1`: `maximum recursion depth has been reached` (O4.8e's class) |
| 34 | `linux/casestudies/page_alloc` | no | 0 | 0 | — | no theorem in the upstream (7 trusted, 18 unannotated); not scheduled at batch 3 (`[AGENT 2026-10-30]`): its annotations name the side file's admitted definitions (`list_node`, `hyp_page_to_virt`, `hyp_phys_to_page`, `find_buddy`; `page_alloc_def.v`, 8 `Admitted`), which the trust rules forbid, so no side file admitting nothing exists for its spec module; nothing to close |
| 35 | `linux/casestudies/page_alloc_find_buddy` | yes | 1 | 0 | — | scheduled at batch 3 (`[AGENT 2026-10-30]`): the side file `page_alloc_def.v` ported like for like (`page_alloc_def.lean`: `PAGE_SHIFT`, `PAGE_SIZE`, `find_buddy`, the three lemmas with Lean proofs); `__find_buddy`: a budget stop at 200000 (`whnf`, 22–27 s); at 800000 and 2000000 (45 s) the script reaches its side conditions (`page ≤ max_int ptrdiff_t`, `page ≪ 12 ≤ max_int u64`, `order < bits_per_int i32`, `4096 ≪ order ≤ max_int i32`, the `find_buddy_result_eq` shapes), where the copy's Lean renderings of upstream's six `rc::tactics` items do not yet fit (the rendering unfinished at the bounded effort: the second item's `etrans; [\|done]` closes its evar by `done` where the Lean `‹_›` finds no hypothesis, the third's `Z.pow_le_mono_r` application hit the recursion bound on an unintended `2 ^ 4096`); kind 3, the first stop the budget |
| 36 | `linux/casestudies/pgtable` | yes | 11 | 2 | 1 | scheduled at batch 3 (`[AGENT 2026-10-30]`; the only bitfield source — R5 feature 3's normalisation in use): the side file `pgtable_lemmas.v` ported like for like (`pgtable_lemmas.lean`: the `Pte`/`Attr`/`Prot` records, `simpl_arguments`, the `SimplImpl`/`BitfieldDesc`/`SimplExist`/`SimplForall` instances, `mm_callbacks`, the constants; coq-record-update's `Settable` not carried — Lean's `{ r with f := v }` is built in, the holes use it); `kvm_pte_valid`, `kvm_set_invalid_pte` close as upstream. Open: `BIT`, `FIELD_GET`, `GENMASK`, `FIELD_PREP`: `Cannot solve side condition … ≤ max_int u64` / `≤ Z.pow 2 64 - 1` — the `lia` counterpart on the dictionary's `Z.pow` (O4.20; upstream's `solve_goal` closes them, `scripts/probes/breadth_batch3_pgtable.v` p1/p2); `kvm_phys_to_pte`, `kvm_set_table_pte`: the frozen `simpl` counterpart leaves the side file's `mk_pte_addr …` folded under the `Pte` projections where Coq's `simpl` reduces them (O4.24, p3–p5), and past it the dictionary's `Z.lor 0 l` (O4.22's family, p8/p9); `kvm_pte_table`: the type system at `FIELD_GET(KVM_PTE_TYPE, pte) == …` — the engine's `normalize_bitfield` extern failing as a nested premise (O4.25); `hyp_map_set_prot_attr`, `kvm_set_valid_leaf_pte`: budget stops at 200000 (`whnf`) with no closing rung found (at 2000000 a `grind` timeout in the tail, 204 s; `kvm_set_valid_leaf_pte` at 2000000 reaches O4.20's shape on the attribute's `Z.lor`ed value) |
| 37 | `linux/pkvm/early_alloc` | yes | 4 | 3 | 1 | `hyp_early_alloc_contig`: the recursion bound at `:29:16` behind the command budget (O4.8e's class) |
| 38 | `linux/pkvm/spinlock` | yes | 3 | 1 | 1 (1), 2 (1) | scheduled at batch 3 (`[AGENT 2026-10-30]`): `spinlock_def.v` ported like for like (the ticket ghost state over iris-lean's `ExclAuth` and the dictionary's disjoint-set counterpart, the `seqZ` counterpart added for its `range`); `hyp_spin_lock_init` closes as the upstream (its manual proof ported step for step); `hyp_spin_unlock` closes with additions — the invariant opened through `inv_acc` under the `*_mono_strong` lemmas where upstream's `iInv` goes through `programs.v`'s `ElimAcc` instances the port does not mirror (a proof route, the correspondence rows' finding), and the cast and ticket bounds its tail leaves (`min_int i32 ≤ owner`, `owner + 1 ≤ max_int u16`, …: O4.20, the probe `scripts/probes/breadth_batch3_pkvm.v`) closed by `spinlock_addition.lean`'s bounds tactic, the theorem under its side file's `maxHeartbeats 600000`; `hyp_spin_lock`: its manual proof (`spinlock_proof.v:36–196`, eight ownership branches with the CAS at the weakest-precondition level) NOT PORTED within the batch's bounded effort — the printed module stops at the unknown name (`manual-proof-host`) |
| 39 | `tutorial/lithium` | no | 1 | 0 | — | not scheduled by ruling (`[USER 2026-10-30]`): the side file is the Lithium tutorial's toy language (`lithium_tutorial.v`, 854 lines, 14 `Axiom`), which the trust rules forbid in a built package; the one theorem a manual proof from it; the denominator stays 296 |
| 40 | `tutorial/quicksort_exercise` | yes | 0 | 0 | — | no theorem in the upstream (the exercise, unannotated); scheduled at batch 1: its code and spec modules elaborate |
| 41 | `tutorial/quicksort_solution` | yes | 3 | 2 | 1 | `append`, `partition` close (the side file `list_proofs.v` ported like for like: `filter_permutation`, `Forall_filter`, `sorted_append_middle_el` over the dictionary's `List.Perm`, `Forall`, `Sorted`, `Transitive`); `quicksort`: its holes name `eapply … => //; [ apply _ | | ]; last first` and the side file's `list_perm_subst` (a setoid rewrite under `≡ₚ`, no Lean counterpart) — no front (O4.9b; the side condition reached without the holes, the review's cuts) |
| 42 | `tutorial/t00_intro` | yes | 1 | 1 | 1 | — (`binary_search` under its recipe's `maxHeartbeats 1000000`, P5; its `rc::lemmas` name the side file `binary_search_defs.v`'s four lemmas, ported like for like, and stdpp's `list_elem_of_lookup_2` as the dictionary's `List.mem_of_getElem?` — a name the printer's L-lemmas recogniser refused for its final `?` until the batch's fix) |
| 43 | `tutorial/t01_basic` | yes | 10 | 10 | 1 | — |
| 44 | `tutorial/t02_evars` | yes | 5 | 5 | 1 | — (`evar_create` trusted, outside the count) |
| 45 | `tutorial/t03_list` | yes | 12 | 8 | 1 (8), 2 (2) | `init`, `is_empty`, `push`, `pop`, `length`, `length_val_rec`, `length_val`, `append` close as upstream; `reverse`, `rev_append` were closed with the addition `reverse_cons_append` of a `t03_list_addition.lean` that no longer exists: they now close through the reversal equation of `RefinedC.LeanSupport.List` (Lean support); `member` is built: its hole, upstream's `set_unfold`, is the Lean-native `simp_all <;> omega` (Lean support) [row corrected 2026-11-25 from the build schedule; the counts in this row were not recomputed]; `test`: a budget stop at 200000 (`transform` in the type-system loop, without its hole too), its hole's `set_unfold` beyond it unmeasured |
| 46 | `tutorial/t04_alloc` | yes | 5 | 4 | 1 | `talloc`: the side condition `has_layout_loc (x_2 +ₗ (↑val - ↑size)) { ly_size := size, ly_align_log := 3 }` left by the solver where upstream's `solve_goal` closes it (behind the command budget; not a budget) |
| 47 | `tutorial/t05_main` | yes | 2 | 2 | 1 | — |
| 48 | `tutorial/t06_struct` | yes | 9 | 9 | 1 | — |
| 49 | `tutorial/t07_arrays` | yes | 3 | 3 | 1 | — (`min_array` under its recipe's declaration-scoped `maxHeartbeats 300000`) |
| 50 | `tutorial/t08_tree` | yes | 17 | 14 | 1 (13), Lean support (1) | measured 2026-11-26 (`lake build`, `scripts/reports/corpus-sweep.py --write-table`), after the three counterparts of `[USER 2026-11-26]`: `member_rec`, `insert_rec`, `insert` close now that the `simpl` counterpart's fixpoint rule contracts a fixpoint of the project being checked on a constructor (`tree_member`, `tree_insert` on `node`), and `sinit` closes through the `set_solver` counterpart (its hole upstream's `apply: NodeRel; try apply LeafRel; set_solver` with Coq's `;` as `<;>`); `member` and `remove` pass the earlier stops, meet the default heartbeat budget and close with the measured figures of `RefinedCExamples/tutorial/recipe.env` (`member` 400000, `remove` 300000; `[USER 2026-11-26]`); `main` meets the budget too, and at 800000 stops at the side condition `x' = true` under `x' = true ↔ 2 ∈ {2} ∪ {3}`; `smember` (`etrans`) and `sremove` (`tree_rel_remove`) as before. The earlier record follows. `empty`, `free_tree`, `init`, `node`, `tree_max`, `sempty`, `sfree_tree`, `sinsert` close (the side file `t08_tree_extra.v` ported: the `tree` inductive, `node_data` and its `SimplBoth` instances, the four functions, `tree_rel`, `tree_rel_trans`, `tree_rel_member`, `tree_rel_insert`; NOT PORTED `tree_rel_tree_max`, `tree_rel_remove`); `member_rec`, `member`, `insert_rec`, `insert`: the frozen `simpl` counterpart's enumerated fixpoints (3.20) leave the side file's `tree_member`/`tree_insert` applied to `node` folded where Coq's `simpl` unfolds them (the probe `scripts/probes/breadth_batch2_t08.v`; O4.19); `remove`: a heartbeat stop at 200000 in the sweep, past the budget the same shape over `tree_remove` at the return (O4.19); `sinit`, `smember`: holes naming `set_solver`, `etrans` (O4.9b; the side conditions reached without the holes, the review's cuts); `sremove`: `rc::lemmas("tree_rel_remove")`, not ported (class 3, the sweep's `side-lemma-unported`); `main`: a heartbeat stop at 200000 in the sweep, past the budget `Cannot solve side condition … x' = true` under `x' = true ↔ 2 ∈ {2} ∪ …` after `assert(smember(&t, 2))` — the solver on a `gset` literal's membership (upstream's mechanism not isolated in this batch) |
| 51 | `tutorial/t09_switch` | yes | 4 | 4 | 1 | — (at the batch all four stopped at the switch's case conjunction, the map literal respelled by the port's own `liRIntroduceTypedStmt`; fixed native-first at the batch's review, F1 — O4.13; `duffs_identity` under its recipe's declaration-scoped `maxHeartbeats 800000`) |
| 52 | `tutorial/t10_loops` | yes | 1 | 1 | 1 | — |
| 53 | `tutorial/t11_tree_set` | yes | 11 | 5 | 1 (3), Lean support (2) | measured 2026-11-26: `init` and `node` close through the `set_solver` counterpart (their holes, upstream's `all: try by set_solver.`, unchanged since the hand rewrite); the six others stay open with the `set_unfold` counterpart of the same day: their holes parse now, and `insert_rec` stops at `naive_solver`'s unrealised implication arm, `tree_max` in `refined_solver (trigger_foralls; lia)`, `member_rec` at `invalid projection`, `insert` and `member` at the default heartbeat budget, `remove` at a hole naming `move:` (`scripts/reports/corpus-open-stops.tsv`). The earlier record follows. `empty`, `free_tree`, `main` close (the dictionary's `set_Forall` counterpart added for the spec); `init`, `node`, `member_rec`, `member`: their holes name stdpp's `set_solver`/`set_unfold`, no front (O4.9b). With the holes cut (`scripts/reports/corpus-open-stops.tsv`, 2026-11-25) `init` and `node` reach the side conditions `{k} ≠ ∅` and `sl ∪ {k} ∪ sr ≠ ∅`; `member` hits the default heartbeat budget and `member_rec` stops on an `invalid projection` error in the type-system loop, so neither reaches its hole's side condition; `insert_rec`, `insert`, `remove`, `tree_max`, re-measured 2026-11-25 (`scripts/reports/corpus-sweep.py --diff-table`; none closes): the `unify … with typeclass_instances` refusal recorded here until then is gone from all four. `insert_rec` and `insert` pass the type-system loop and stop, behind their unparsable `set_unfold` hole, at the side condition `{x_3} ∪ (x_1 ∪ {x_3} ∪ x_2) = x_1 ∪ {x_3} ∪ x_2`; `tree_max` passes the loop and the side-condition tail and stops in its hole, whose `set_unfold_trigger` reaches the parked `set_unfold` counterpart (with the hole blanked on a scratch copy: `x' ∈ x_1 ∪ {x_3} ∪ (x_5 ∪ {x_7} ∪ x_6)`); `remove`, with its one unparsable hole cut, meets the default heartbeat budget inside the type-system loop |
| 54 | `tutorial/VerifyThis/t01_refinements` | yes | 3 | 3 | 1 | — (`avg_1` unannotated, `avg_2` trusted, outside the count) |
| 55 | `tutorial/VerifyThis/t02_ownership` | yes | 3 | 3 | 1 | — (`test` unannotated) |
| 56 | `tutorial/VerifyThis/t03_ownership_and_refinements` | yes | 2 | 2 | 1 | — |
| 57 | `tutorial/VerifyThis/t04_loops` | yes | 3 | 2 | 1 | `reverse_2`: `Cannot solve side condition … l1.reverse ++ x_1 :: x_2 = (x_1 :: l1).reverse ++ x_2`, the identity upstream's `normalize_and_simpl_goal` closes and the counterparts' `reverse` on a variable tail leaves (O4.14 (b), `RefinedC/Tactics/STATUS.md`) |

Aligned-semantics status: verified under RefinedC's logic over the aligned semantics
(policies A1: signed remainder; B1: arithmetic signed right shift). A1 changed the upstream-route figure from 207 → 206:
`fsm_slot_for_key` moves from kind 1 to kind 2. Its unamended proof's quotient
bound is a new alignment side condition, separately identified from the frozen
automation limits on upstream obligations. The other three previously closing `%`
clients retain their upstream-route scripts.

Totals: 54 sources in the consumer, 275 upstream theorems scheduled from them (69 at the baseline's 14 sources, 103 at the
breadth survey's batch 1, `[AGENT 2026-10-29]`, 80 at its batch 2, 23 at its batch 3, `[AGENT 2026-10-30]`),
with a headline count of proofs closed as upstream closes them and with additions that is superseded: see `RefinedCExamples/PROOFS.tsv`.
**1 upstream-route alignment-side-condition stop (A1), closed with an addition**, is reported beside those figures and
never summed as another success. Historical upstream-route totals were 55 at the baseline, 62 after R5's features 1–4,
151 after batch 1, 155 after its review, 200 after batch 2 and 207 after batch 3 (the updates below; kinds ratified
`[USER 2026-10-30]`). The five additions were, at that baseline, `examples/reverse.c`'s `reverse` and `tutorial/t03_list.c`'s `reverse` and
`rev_append`, each through `reverse_cons_append` in its `<src>_addition.lean`; `linux/pkvm/spinlock.c`'s `hyp_spin_unlock`
through `spinlock_addition.lean`'s bounds tactic; and `fsm_slot_for_key` through `mutable_map_addition.lean` under A1. Since then the three `reverse_cons_append` additions were replaced by a shared lemma of `RefinedC.LeanSupport.List` (removed from `reverse.c` on 2026-11-25); the other two remain. Since 2026-11-26 `RefinedC.LeanSupport.List` and the ground-bound preparation of the `lia` counterpart (`RefinedC.LeanSupport.GroundBounds`) are opt-in `[USER 2026-11-26]`: the sources whose proofs need one import it by name, and the 14 proofs that do are listed under D4 of `docs/dev/history/RELEASE-REMEDIATION.md`. They are proofs with Lean support, not kind 1; the rows of the table below were not recomputed for this.

B1 (arithmetic signed right shift; ratified `[USER 2026-11-01]` at b04b29a8, landed at 688e83d4) preserves
these 206 upstream-route closures and five additions and introduces no upstream-route stop (no typing
rule changed, so the upstream figure cannot move). Its `sar` source proof (`examples/project/src/alignment_sar.c`)
is a project-owned specification with a kind-2 addition; see [the owned alignment example](../examples/project/src/alignment_sar.c)
and never in this figure; it adds no upstream theorem and no Core refinement result.

Three sources are not scheduled (21 theorems): `examples/scheduler/src/fdsched` (20; its side file's four `Axiom`s, a ruling) and
`tutorial/lithium` (1; excluded by ruling), and `linux/casestudies/page_alloc`, which carries no theorem in upstream. A recursive typedef
(a `_rec` definition whose body uses `self`, 23 sources) is blocking only where it is the shape `btree` has: the
consumer's `t04_alloc` and `t05_main` elaborate their recursive `alloc_entry_t_rec` through the heads `f_equiv'` carries
(`optionalO_type`, `constrained`); batch 1's recursive sources (`mpool_simpl`, `queue`, `talk_demo2`, `talk_demo3`, `tests`'
`tree_t` and `test2`, the three VerifyThis lists) all elaborate their spec modules; the unscheduled recursive sources are
unmeasured until they are scheduled.

The unit's updates, feature by feature (each measured by the sweep over the source's modules on the feature's tree):

- R5 feature 1 (the mutable-map side-file lemmas): `examples/mutable_map` 4 → 7 — `fsm_get`, `fsm_insert`, `fsm_remove`
  closed (22.7 s, 51.4 s, 27.5 s under their recipe figures); the total 55 → **58 of 296**.
- R5 feature 2 (`typing/naive_simpl.v` ported, the mutable-map side file's `can_solve_hook := naive_solve` registered):
  `examples/mutable_map` 7 → 7 — the three close as before under the new hook (22.3 s, 49.8 s, 27.9 s); `fsm_probe`'s
  stop is unchanged and restated (the `Nat` `%` equation above, not a hook-decided side condition), `fsm_init`'s and
  `fsm_realloc_if_necessary`'s unchanged; the total stays **58 of 296**.
- R5 feature 3 (the bitfield normalisation tactic and its two hints): no source changes — `pgtable`, the one bitfield
  source, is not scheduled (its row names what it needs first); the capability is in place (the regression probes in
  `RefinedCTest/Search/UpstreamReplays.lean` and `CaesiumReadout/AutomationTests.lean`); the total stays **58 of 296**.
- R5 feature 4 (recursive typedef automation: the `Proper` theorems of `tyexists_type`, `frac_ptr_type`, `optional_type`
  and `optionalO_type` stated over their heads, the `++` counterpart keyed on `HAppend.hAppend`): `examples/btree` 0 → 4 —
  the spec module elaborates (2.2 s; `btree_learn` with it) and `free_btree` (2.3 s), `new_btree` (6.8 s), `safe_exit`
  (1.4 s), `xmalloc` (3.1 s) close; `btree_member` at its side-condition holes (the side file's unported lemmas),
  `key_index` at `split_blocks`'s `unknown free variable` (O4.8f); the total 58 → **62 of 296**.
- The breadth survey's batch 1 (`[AGENT 2026-10-29]`): the 21 unscheduled sources
  needing no side file and no `rc::import`/`rc::tactics`/`rc::lemmas` item scheduled from their Lean-annotated copies — 103 upstream
  theorems, 89 closed (the sweep of record on the batch's tree): `container_of` 1, `intptr` 16, `lock` 6, `mpool_simpl` 4,
  `pointers` 6 of 8, `queue` 6, `simple_union` 3, `talk_demo1` 2, `talk_demo2` 3, `talk_demo3` 3, `talk_demo_alloc` 1 of 2,
  `talk_demo_alloc_full` 6 of 8, `tests` 21 of 24, `linux/casestudies/early_alloc` 1 of 2, `t09_switch` 0 of 4, the four
  VerifyThis sources 3, 3, 2 and 2 of 3; `flags` and `quicksort_exercise` carry no theorem. Two gaps fixed like for like on the
  way (the `∃ₜ` notation's inner levels in `RefinedC/Typing/Exist.lean`; the printer's unfold argument of a parametrised typedef and
  its assert hint with two existentials), the 14 stops recorded by class (O4.13–O4.16, O4.8e, O4.2d); the total 62 → **151 of 296**.
- The batch's review (`[AGENT 2026-10-29]`): the switch stop was the port's own
  `liRIntroduceTypedStmt` respelling the `Switch`'s case map, fixed native-first — `t09_switch` 0 → 4 (`duffs_identity` under its
  recipe's `maxHeartbeats 800000`); the total 151 → **155 of 296**. Its F2, F3 and F5 restate three classifications (O4.14 (a)'s
  mechanism, the `whnf` site of `test1`/`test_bits` as O4.17, O4.15 as a deferrable transcription limitation); F7 aligns the
  upstream's `bool` `if` on `bif decide …` in every copy (the dictionary's row; the six theorems of `paper_example_2_1` and
  `talk_demo_alloc_full` that carried the Prop `if` re-measured, closing as before).

- The breadth survey's batch 2 (`[AGENT 2026-10-30]`): the 13 cheapest of the 22 unscheduled
  sources scheduled from their Lean-annotated copies — the 8 with inline `rc::tactics` items and no side file (`malloc1`, `mpool`,
  `ocaml_runtime`, `paper_example_2_2`, `reverse`, `shift`, `t03_list`, `t11_tree_set`) and 5 with a small side file ported like for like
  (`binary_search`, `tagged_ptr`, `quicksort_solution`, `t08_tree`, `t00_intro`); 80 upstream theorems, 45 closed as upstream and 3 with
  additions: `shift` 2, `malloc1` 2 of 3, `ocaml_runtime` 1, `reverse` 4 of 8 (+1), `t03_list` 8 of 12 (+2), `mpool` 7 of 10, `t11_tree_set`
  3 of 11, `tagged_ptr` 4 of 6, `t08_tree` 8 of 17, `binary_search` 3 of 5, `quicksort_solution` 2 of 3, `t00_intro` 1,
  `paper_example_2_2` 0 of 1 (its spec a capability gap). Fixed on the way: the printer's stale binary found (batch 1's L-unfold-arg fix had not
  been rebuilt into it) and the printer's keyword escaping (L-keyword: `local`, `from` as binders); the dictionary's `set_Forall`, `Transitive`,
  `Sorted` counterparts; the `case` counterpart's metadata loss (O4.18, a bug fix under the freeze). The stops recorded by class (O4.9b's holes without
  a front — 12 theorems, 10 at the side condition the hole addresses and 2 past a budget —, the Lithium port's `unify` mark — 4 —,
  O4.17's shape, O4.19–O4.23; two unestablished, three budget stops); the total 155 → **200 of 296**, 0 → **3 with additions**.

- The breadth survey's batch 3 (`[AGENT 2026-10-30]`): the last unscheduled sources — the
  ones with a large hand-written side file, the three Linux case studies and the scheduler — each under a bounded effort; 23 upstream
  theorems scheduled from six sources, 7 closed as upstream and 1 with additions: `linux/pkvm/spinlock` 1 of 3 (+1 with additions;
  `spinlock_def.v` and two of `spinlock_proof.v`'s three manual proofs ported), `examples/VerifyThis2021/challenge2` 4, `challenge1` 0 of 2,
  `linux/casestudies/pgtable` 2 of 11, `page_alloc_find_buddy` 0 of 1, `examples/quick_sort` 0 of 2; `linux/casestudies/page_alloc` (no
  theorem; its side file admits 8) and `examples/scheduler/src/fdsched` (its `axioms.v` declares four `Axiom`s, forbidden in a built
  package: a ruling as `tutorial/lithium`'s) not scheduled. Fixed on the way, native-first with witnesses: the Lithium port's
  `refined_solver` unfolding `Ne` with `Not` (the dictionary's `≠`) and `normalize.v:38`'s entry restated at the insert spelling; a `seqZ`
  counterpart added to the dictionary. The stops recorded by class: O4.20 (six theorems in this batch — one of pkvm's, covered by the addition, and five of pgtable's —,
  eight in all with batch 2's two), O4.9b's holes without a front (challenge1), the frozen `eauto` counterpart's domain (O4.26, quick_sort), two new frozen limits
  (O4.24 the `simpl` counterpart on a side file's definition under a record projection, O4.25 the engine's `normalize_bitfield` extern as a
  nested premise), the dictionary's `Z.lor 0 l` (O4.22's family), three budget stops with no closing rung, an unported manual proof;
  the total 200 → **207 of 296**, 3 → **4 with additions**.

At the review of batch 1 (its F1 fix; the batch's four groups of `scripts/reports/corpus-sweep.py` on the batch's tree, one module
re-run alone after a git-lock race between the concurrent runs, the baseline's 78 modules swept on the same tree, the switch's
four and the two `bif`-aligned sources re-swept on the review's tree): 93 of the batch's 103 closed and 10 stopped — `test_fn_params`
(O4.15), `test1`, `test_bits` (O4.17's site, the sweep's class `heartbeats`), `ptr_id_test`, `ptrs2` (O4.16), `alloc`, `alloc_1`,
`alloc_2_alt`, `reverse_2` (O4.14), `hyp_early_alloc_page1` (O4.8e) — and the baseline's 64 of 72 as before (the same 8 stops:
`btree_member`, `fsm_init`, `fsm_probe`, `hyp_early_alloc_contig`, `talloc`, `fsm_realloc_if_necessary`, `key_index`, the consumer's
designed stop): **155 upstream theorems of 296 as upstream, 0 with additions** plus the consumer's two
demonstrations. Sources in the consumer: 35, of which 23 fully
closed (the 10 above and `container_of`, `intptr`, `lock`, `mpool_simpl`, `queue`, `simple_union`, `talk_demo1`, `talk_demo2`,
`talk_demo3`, `t09_switch`, `VerifyThis/t01_refinements`, `t02_ownership`, `t03_ownership_and_refinements`), 2 with no theorem
(`flags`, `quicksort_exercise`).

Regeneration: `python3 -I scripts/reports/corpus-sweep.py` (the 175 theorem-bearing printed modules, about 20 minutes in one run — a
module list per run for a parallel split, the runs' `lake env` invocations racing on the packages' git config lock at four
abreast, a `could not lock config file` line a process artefact to re-run, never a status; `harvest.tsv` and the per-module
logs under `.tmp/sweep/`), the `closed` rows summed by source; a stopped module's genuine stop past the command
budget by `lake env lean -DmaxHeartbeats=2000000 <module>` from `RefinedC/` (a diagnostic, never a figure of record:
the figure is the sweep's).


## Libxml2 CP68 application workload (separate denominator)

**Historical.** Four of these targets remain on main (`xmlDictHashName`, `xmlDictCombineHash`, `xoroshiro64ss`,
`xmlBufShrink`); the others were removed on 2026-11-24 and are not part of this repository. The table records the measurement as it was.

Upstream is CP68 `c6abac5d:RefinedCLibxml2/`, whose own storage/wrapping side
files are part of this baseline. The 25 completed upstream targets were measured
through a script since removed (the four retained functions are built with the corpus); the other 44 upstream outcomes are not
port stops. These figures are **never summed with the 296 above**.

| Source under libxml2/surface | Upstream targets | Kind 1 | Kind 2, separate | Kind 3 | Default stop witnesses |
|---|---:|---:|---:|---:|---|
| dict_hash.c | 4 | 3 | 0 | 1 | S6, port unifier / O4.7f |
| dict_limit.c | 1 | 0 | 1 | 0 | Upstream-only S1 / O5.6a remains in `RefinedC/Tactics/STATUS.md`; separate field equations and rewrite tail close SetLimit |
| buffer_core.c | 14 | 11 | 1 | 2 | Two S15 (naive_solver's backtracking-tail `H : _ → _` arm: End, IsEmpty) after the S5 specialise and S14 False arms' realisation 2026-11-02, which closed eight; Dump closes after port simplify_eq repair. Upstream-only S12 / O5.6q remains in `RefinedC/Tactics/STATUS.md`; separate bound lemma closes BufferLength |
| buffer_create.c | 2 | 0 | 0 | 2 | S16 BufCreate at `eauto`'s `∨` core hint (O5.6c) after the S5/S14 arms; S13 simpl / O5.6r |
| buffer_compat.c | 3 | 3 | 0 | 0 | Empty/constant bodies, not substantive |
| dict_compat.c | 1 | 1 | 0 | 0 | Empty body, not substantive |
| **Libxml2 only** | **25** | **18** | **2** | **5** | Historical measurement. See the [current libxml2 inventory](../RefinedCExamples/libxml2/surface/README.md). Two mutex helpers outside this table |

The surface README records each message, goal, body kind and callee assumption;
SIDEFILES maps all original side files to CP68 and inventories every addition.
The frozen packages' STATUS rows retain the limits even where additions close
a target. The audit's smaller cbn and lia-congruence discrepancies are recorded
there too, without attributing an additional target stop or closure to them.

## Regeneration

```bash
source scripts/env.sh
scripts/upstream/baseline.sh            # the 57 sources, one at a time (about 15 minutes); records under .tmp/upstream-baseline/
scripts/upstream/baseline.sh --table    # the table above, from the records
scripts/upstream/baseline.sh --only examples/lock,tutorial/t03_list   # a subset (a source requiring spinlock needs it run first)
```

Prerequisites: the upstream built in its switch — the frontend (`deps/refinedc/_build/default/frontend/main.exe`) and the
theories (`cd deps/refinedc && dune build theories`, by the user); the script is red without them. The table
is current at a landing when the records it renders come from a run on the pinned upstream: the script checks
`deps/refinedc` is at the pin and stops otherwise.

## What was not run, and why

Nothing of the 57 was left out; every source ran to completion, no timeout, no cap hit. Not measured: upstream's own
`dune build` (parallel, `DENY_WARNINGS`) as a single command — replaced by `coqc` per file with the generated `dune`'s
flags, which is what that build runs; `tutorial/adequacy/adequacy.v` and the Lithium tutorial theory, which are not
sources (above).
