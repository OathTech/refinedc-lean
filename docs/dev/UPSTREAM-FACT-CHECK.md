# Fact-check: what this repository says about RefinedC and the other projects it cites

2026-12-09, on `main` at `f1cf6e69`, branch `docs/upstream-fact-check`. [AGENT]

The question: would the RefinedC authors, and the authors of the other projects
cited here, find what this repository says about their work true, properly
qualified and fairly credited? Upstream Cerberus is in scope; cerberus-lean is
not.

## Verdict

The factual statements about upstream's behaviour hold. Every alleged defect
of RefinedC that was tested (about 25, run on upstream's own frontend and
`coqc` at `2e89846b`, or read in its source) is real at that commit, and no
comment or document alleges an upstream bug that is not there. The numbers
attributed to upstream (57 sources, 296 theorems, 15 trusted, 37 unannotated,
the `Admitted` and `Axiom` counts, the pins) were recounted and are right.

What the authors would object to is of four other kinds, in this order:

1. **Findings published before they are reported.** `docs/dev/UPSTREAM-TRAY.md`
   lists findings about RefinedC and Cerberus, none reported, and held notes
   about libxml2 until 2026-12-09; three documents said "reported" or "filed"
   of them. Open, for the owner (below).
2. **Credit and independence.** Nothing said the port is independent of the
   RefinedC authors; the authors were named only as "Sammler et al."; several
   third parties one step behind RefinedC's copies were not credited. Corrected.
3. **Discoveries that are upstream's own.** A1 was called a bug fix without
   saying that upstream's source marks the case as a TODO; two model
   differences that upstream documents and warns about were listed as findings.
   Corrected in the user-facing documents.
4. **"Upstream's" used for this port's counterparts.** `--compat` and
   `RefinedC.Compat` were called upstream's translation, rules and automation
   "and nothing else". They are Lean counterparts, with reimplemented tactics
   and search, two changed machine rules, and inputs refused that upstream
   accepts. Corrected.

## How it was checked

- Upstream RefinedC at the pin (`deps/refinedc`, `2e89846b`, with its built
  frontend and `coqc`) and a fresh clone of upstream `master` (`e52b77f6`,
  2026-12-04).
- The paper's metadata and abstract (Crossref and OpenAlex for
  doi:10.1145/3453483.3454036; https://plv.mpi-sws.org/refinedc/). The PDF's
  body text was not read: no PDF tool on the machine.
- The public trackers and sources of RefinedC, Cerberus, libxml2, OCaml 4.14.2,
  Rocq 9.1.0, Iris, std++, Lem, Linux (v5.12, v5.15) and verifast-play.
- Four independent reviewers with unrestricted scope, one each for licensing
  and provenance, the user-facing documents, the development records, and
  comments in source files. Their externally checkable findings were checked
  again before a correction was made.

## The README's description of RefinedC

| Claim | Result |
|---|---|
| Title, PLDI 2021, "Sammler et al." | True. Six authors: Sammler, Lepigre, Krebbers, Memarian, Dreyer, Garg. Now named. |
| "from MPI-SWS and collaborators" | True and thin: four at MPI-SWS, Krebbers at Radboud, Memarian at Cambridge. Now stated. |
| Annotations combine refinement and ownership types | True (the abstract's words). The gloss is tightened. |
| "checks each function … automatically" | Overclaim on upstream's behalf. The paper says "requiring minimal user intervention"; upstream's README says side conditions may be left to the user. Qualified. |
| A Coq proof, in Iris, about Caesium | True. Upstream's words are "a deep embedding of our Caesium C semantics (in Coq)" and a semantic model "encoded in Iris". The frontend and Cerberus, on which it is built, were not mentioned; added, with Lithium. |
| The meaning of "foundational" | Right in substance: the paper's is "producing a proof of program correctness in Coq", with the type system's soundness justified in Iris. Now says the theorem is about the translated program's Caesium semantics. |
| The repository URL and commit `2e89846b` | True. `2e89846b` was upstream's `master` on 2026-09-11. Upstream has moved seven commits since (Iris and Rocq updates, to Rocq 9.3; no change to `lang.v`'s arithmetic or the frontend). Now dated. |

## Corrected on this branch

All are text. The three Lean files change in comments and module documentation
only; each was elaborated by itself and gave no diagnostic (below).

**Independence and credit**
- `README.md`: the paragraph above; a statement that the port is independent,
  not written, reviewed or endorsed by the RefinedC authors, with defects to be
  reported here. Same sentence in the module documentation of `RefinedC.lean`
  and `RefinedC/Compat.lean`.
- `NOTICE.md`: the six authors, the paper, and the contributors that upstream's
  history names at the pin.

**Claims about upstream**
- A1 "corrects a bug" (`README.md`, `RefinedC/Caesium/README.md`,
  `RefinedC/Caesium/CORRESPONDENCE.md`, `BACKLOG.md`'s "obvious bugs fixed"):
  now says that upstream's `lang.v:313–316` marks the side condition as a TODO,
  with its thanks to William Mansky.
- Scalar compound literal and `case` after `default` (`README.md`): "which
  upstream RefinedC mistranslates or crashes on" now says what happens, that
  upstream marks the first `FIXME?`, and that neither is reported.
- `--compat` "translates as upstream does and prints upstream's warnings"
  (`README.md`, `docs/SETUP.md`, `docs/PUBLIC-ALPHA.md`,
  `RefinedCExamples/README.md`, `RefinedCExamples/rc-project.toml`): it
  translates what it accepts as upstream does, refuses some inputs upstream
  accepts (the scheduler source among them), and its attribute warning is this
  port's: upstream prints none.
- "The port of upstream RefinedC and nothing else" (`RefinedC/README.md`,
  `RefinedC/Compat.lean`, `docs/SETUP.md`, `README.md`): the port without its
  extensions, with A1 and B1 in both roots and reimplemented tactics and search.
- "205 by upstream's generated script" (`README.md`): the Lean counterpart of
  it, printed by this port's frontend and run by this port's tactics.
- Evaluation order and block-scoped variables (`README.md`,
  `docs/PUBLIC-ALPHA.md`): upstream documents both and its two warnings are
  about them (`refinedc check --help`, `--no-extra-analysis`).
- "56 of 57 identical" (`docs/UPSTREAM-REPORTS.md`, `docs/PUBLIC-ALPHA.md`):
  after the normalisations N1 and N2; 7 code files are identical as written.
- Lithium "the proof language" (`RefinedC/README.md`,
  `RefinedC/Lithium/README.md`): the paper's "separation logic programming"
  language.
- "Reported to RefinedC" (`frontend/NORMALISATION.md`, twice), "upstream
  filing" (`RefinedC/Caesium/lang.lean`), "filed upstream through the tray"
  (`docs/dev/upstream-tray/01-…-analysis.md`): not reported.
- Stale: `RefinedC/README.md` named a `scripts/refinedc-lean init` that does
  not exist; `docs/UPSTREAM-REPORTS.md` said the compound-literal refusal was
  still to come.

**Licensing and provenance** (`NOTICE.md`, the per-directory `LICENSE.md`
files, `tests/upstream-reference/README.md`)
- `NOTICE.md` pointed to `scripts/semantics-pin.env`, which does not exist, and
  to `.lake/packages` for the frontend's dependencies. Now
  `frontend/lake-manifest.json` and `frontend/.lake/packages` (corrected
  again on 2026-12-10: the root's `.lake/packages`).
- **A relabelling, confirmed by the owner [USER 2026-12-09].** Upstream's generated Coq under
  `tests/upstream-reference/linux/` and `examples/mpool/` was labelled
  BSD-3-Clause while the Lean generated from the same sources is labelled
  GPL-2.0 and Apache-2.0. Upstream places its whole `linux/` folder, into which
  it writes these files, under the GPL (`ARCHITECTURE.md`, `linux/README.md`).
  They are now labelled GPL-2.0-only and Apache-2.0.
- `examples/malloc1.c` is based on Alastair Reid's verifast-play (Copyright
  Alastair Reid 2020, BSD-3-Clause), as its first lines say. Upstream's copy
  has the link and not his copyright line. Now credited.
- `spinlock.c` ("Original version from Hafnium") and `mpool_simpl.c` (a
  reduction of the Hafnium pool): said so beside the BSD label.
- Linux files: Quentin Perret named; noted that the kernel's `pgtable.c` and
  `nvhe/spinlock.h` carry Google's and Will Deacon's notice, which RefinedC's
  copies, and so these, do not.
- "GPL-2.0" and "GPL-2.0-only" were used for the same files in three
  documents. Now GPL-2.0-only, with upstream's own wording quoted once.
- "The header comment of each copy records its source": not so for the eight
  scheduler files. "Each generated module says so": not so for five one-line
  modules. Both statements now give the exceptions.
- OCaml: Pierre Weis and Xavier Leroy named as the files do. libxml2: the hash
  macros of `include/private/dict.h` named beside `dict.c`.
- The first row of `NOTICE.md` said all eight library directories follow
  upstream's Coq "module by module"; `Search`, `Tactics`, `Adequacy` and
  `LeanSupport` do not, by their own READMEs.

**The tray** (`docs/dev/UPSTREAM-TRAY.md`, `docs/dev/upstream-tray/`)
- A dated status note at the head: nothing is reported; what upstream already
  knows or has fixed.
- Row for the unary operators: RefinedC issue #34 (open since 2021-03-04)
  shows the same output. Row for name capture: related issue #47.
- Rows for the compound literal and `relative_path` said "not run on native
  RefinedC"; both were run today and reproduce.
- Draft 05 (Cerberus, `size_t`): fixed in upstream Cerberus by `e29a8ec9f`
  (2026-11-16). Marked; not to be filed.

## Open, for the owner

1. **The tray ships unreported findings.** The decision of 2026-12-02 keeps the
   file as it is. Two facts are new since then:
   - The file held notes about libxml2 from an earlier development. They were
     removed from it on 2026-12-09. They have not been examined by a person,
     nothing has been reported, and they are not characterised here.
     libxml2's maintainers set their own rules for reports; any report will
     be made by a person.
   - The punch list's "none is confirmed" no longer holds: some rows are
     already fixed or tracked upstream.

   (This item was shortened on 2026-12-10: unexamined notes about libxml2
     are not published, and a description of them is not either.)

   Recommendation: before the repository is public, tell the RefinedC authors
   about the frontend findings (a comment on #34 and one issue would cover most
   of them), and keep the libxml2 notes out of the public tree until a person
   has examined them. About 150 of the tray's 260 rows are
   notes of an earlier, unpublished development with no third-party finding, and
   their witnesses cannot be opened from this repository; cutting the tray to
   the findings would serve a reader better.
2. **The root `LICENSE`** has one copyright line, this company's, over a
   repository it describes as mostly derived from RefinedC. The BSD conditions
   are met (upstream's notice is shipped unchanged and pointed to).
   Recommendation: add upstream's line, "Copyright: RefinedC developers and
   contributors", above it. Not changed here: it is the licence file.
3. **The package is named `RefinedC`** and `lakefile.toml` has no
   `description`, `homepage` or `license`. Recommendation: a description that
   says "independent Lean 4 port of RefinedC". Not changed here: package
   metadata.
4. **Non-wrapping unsigned arithmetic** is in the tray three times as a finding
   "for examination". It is upstream's documented design (`README.md`: unsigned
   addition "can overflow (which leads to undefined behaviour in RefinedC)";
   the route is `examples/wrapping_add.c`). The head note says so; the rows are
   unchanged.

## Found and not changed

The [work list](#work-list) at the end has each of these, and the smaller
ones, as one item with its place.

These need an edit to a source file behind a gate, or to a record of a
decision, and are left for a follow-up.

- **C sources under `RefinedCExamples/`** (the frontend gate compares their
  generated modules):
  - the eight scheduler files have no "Adapted from RefinedC" header, though
    `fdsched.c` differs from upstream in 289 lines;
  - 117 file headers cite `deps/refinedc/…`, a path that is not in the public
    tree;
  - four Linux headers cite a "class" in `NOTICE.md` that it does not have;
  - `pkvm/spinlock.c:4` names a module root `corpus` that is now
    `RefinedCExamples`.
- **Citations of upstream line numbers.** Of 94 read by hand, 4 are a line or
  more off (4.3%); of 1085 docstrings of the form `file.v:N`, about 78 do not
  name the exact line. The content is nearby in each case. The clusters are
  `RefinedC/Lithium/syntax.lean`, `definitions.lean`, `bitfield.lean`,
  `mutable_map_extra.lean` and `pkvm/spinlock/spinlock_proof.lean:41,120`
  (cites `36–196` and `198–318` for `36–255` and `258–418`).
  `RefinedC/Typing/Automation.lean:176` prints "102" in an error message for
  `automation.v:103`.
- **Frontend comments** (the frontend gate):
  - `AilToCoq.lean:25–28` says "like for like … the same rejection sites" of a
    file that departs from upstream in the default mode;
  - `frontend/lakefile.lean` says "the pinned Cerberus" for cerberus-lean;
  - `AilToCoq.lean:36,178` name an older cerberus-lean pin;
  - the usage text says "RefinedC's two extra analyses" for upstream's.
- **Wording of records.**
  - `docs/dev/history/RELEASE-REMEDIATION.md:244–245` ("upstream's Caesium,
    perfected", "what Caesium gets wrong") and
    `docs/dev/history/REFINEDC-ASSESSMENT.md:183` ("a donor bug") read badly to
    an upstream author. They record decisions and are not reworded here.
  - `docs/dev/RELEASE-EVIDENCE.md` says "Cerberus" with commit hashes that are
    cerberus-lean's.
  - The status word `upstream-bug-fixed` and the file name
    `differential-filed.tsv` suggest more than they mean.
- **Feature suite, `tests/features/cases.tsv` notes** (corrected in
  `COVERAGE.md` and the suite's README, not in the table):
  - `control.loop_break` and `control.loop_continue` are recorded as "Lean
    proves, upstream blocked". Upstream stops on the spelling `>=` in a negated
    branch and proves both with `0 <= n`. The specimens should be re-spelt and
    `>=` given its own case.
  - `arithmetic.unsigned_wrap` blames "Caesium overflow policy"; Caesium
    wraps, and the typing rule's side condition is what refuses.
  - Six rows cite RefinedC's `ail_to_coq.ml` for refusals that Cerberus makes
    (bit-fields, `_Complex`, `_Generic`, VLAs, a union literal,
    `atomic_fetch_add`), and three notes say "native RefinedC" of a Cerberus
    fold or diagnostic.
  - `atomics.thread_fence` fails upstream because the callee has no
    specification, not for the reason its reference column implies.
- **Tray rows about layout** (packed, atomic alignment, `long double`): "false
  contract" means false for GCC on x86-64. Cerberus and RefinedC mark two of
  the three with their own `TODO:hack` and `FIXME` comments.
- **`docs/licenses/GPL-2.0.txt`** is the FSF's text, not upstream's
  `linux/LICENSE` (the kernel's file), which is what upstream points to.
- **Smaller.** `upstream-baseline.md:59` says 61 C files (62 with
  `frontend/stubs.c`); `RefinedC/Typing/README.md` says 34 upstream typing
  modules where the ledger has 40 sections and says 33;
  `RefinedCTest/Lithium/solvers_tests.lean:10` says std++ has no tests of
  `simplify_eq` (it has); stale parity figures in three charters; "Coq" about
  2900 times against "Rocq" 32 (upstream's README still says "Coq 9.1.0").
- **Worth telling upstream** beside the tray's rows: the comment at
  `lang.v:326–328` on `≫` (it says a shift of a negative value gives 0;
  `Z.shiftr (-1000) 10 = -1`), and `simpl_eq_1_sym` at
  `simpl_instances.v:295`, stated with `simpl_eq_0` (still so on `master`).

## Checked and true

- Upstream's behaviour as the user-facing documents describe it: A1 and B1
  against `lang.v`; pointer bytes most significant first (`val.v`); the two
  warnings and where they fire; strong CAS; `_Noreturn`, `const`, `packed` and
  unknown attribute namespaces translated without a diagnostic; the adequacy
  theorem and tutorial; the preprocessor recipe and Cerberus settings.
- The licence texts in `docs/licenses/` are byte-identical to the originals at
  the stated revisions (RefinedC, std++ `c3186aad`, Iris `b3495ef9`, OCaml
  4.14.2, Rocq 9.1.0, libxml2 v2.15.4, Apache-2.0). Every notice in the
  upstream originals that were compared is kept in the copies.
- Cerberus (BSD-2-Clause, the copyright line and names), Lem and the Lean
  dependencies are described as their own licence files describe them.
- `tests/upstream-reference`: 57 sources, 462 files. `PROOFS.tsv`: 296 rows,
  205 + 20 + 11 + 10 + 10 + 1 built, 38 open, 1 absent.
- The Lean report (draft 03) reproduces on Lean 4.35.0 and 4.36.0.
- The feature suite's upstream column: the upstream side of all 304 cases was
  run again at `2e89846b` with an unmodified copy of the runner
  (`python3 tests/features/run.py --backend rocq --jobs 1 --compare`) and
  differs from `tests/features/cases.tsv` in no case. No upstream failure is
  an artefact of the harness. The Lean side was not run.

## Not checked

- When the feature suite's upstream outcomes were first measured: no record
  of that run survives. They were measured again today (below).
- The ledgers' `identical` rows one by one, and the port-side figures of the
  reports; `scripts/report.sh` was not rerun.
- That `tests/upstream-reference` is byte-for-byte upstream's output (needs a
  run of upstream's tool over the 57 sources).
- The paper's body text and the dissertation, for limitations the authors
  already state.
- Whether any libxml2 report upstream derives from this project; the legal name
  of the copyright holder; the open question on Rocq's licence in `NOTICE.md`.
- `scripts/check.sh` and `scripts/check-frontend.sh` were not run on this
  branch. The three Lean files edited here (`RefinedC.lean`,
  `RefinedC/Compat.lean`, `RefinedC/Caesium/lang.lean`) were each elaborated
  with `lake env lean <file>` against the library built on `main`: exit 0 and
  no output. That is not a build of the modules that import them.

## Work list

Every finding that is not corrected on this branch, one item each, so that it
can be handed out. "Owner" items need a decision; the rest are edits. Line
numbers are those of `main` at `f1cf6e69`. Items W1–W4 are the open decisions
above; "Found and not changed" above describes W5–W17 at more length.

**Done on the branch `release/fact-check-verify`, 2026-12-09** (the owner's
rulings on W1–W7 [USER 2026-12-09]; the rest are the edits the items ask
for). The text above and the tables below are as they were written.

- W1: the tray is cut to third-party findings and has no libxml2 row; each
  row is written to serve as the source for the owner's note to the RefinedC
  authors, which is not sent yet. With the libxml2 rows gone, W39–W41 have
  nothing left to edit.
- W2, W4 (confirmed), W7 (the kernel's file replaces the FSF text at the same
  path).
- W3: `description` and `licenseFiles`; no `homepage` (the tree states no
  public address) and no `license` (the reason is beside the field).
- W8–W14, W16–W20, W22, W23, W24–W34.
- W36–W38, W42, W54 (rows in the tray; nothing reported), and the tray's
  rows of W18, W43 and W45. Of W37, `01-…-analysis.md` is now under
  `history/`.
- W55: the notes only. The two specimens are not re-spelt and `>=` in a
  negated branch has no case of its own.
- W56–W62.

W5 and W46 were done on 2026-12-10, at an outside reader's recommendation
and as one commit of their own: the charter and the other current documents
state the decision in neutral words, the decision unchanged, and the two
records, both under `history/`, each have one dated note.

W50 was done on 2026-12-10: the current documents point to
`RefinedCExamples/PROOFS.tsv` and quote no figure; the plan and the tactics
record that had the others are under `history/`.

Not done: W6 (not now [USER 2026-12-09]); W15, W21, W35, W44,
W47–W49, W51–W53, W63; `RELEASE-EVIDENCE.md` for W43 and W45; the specimens of W55.
`BACKLOG.md` has one item for these.

**Owner decisions**

| Id | What | Where |
|---|---|---|
| W1 | Whether the tray ships with unreported findings; tell RefinedC first; the libxml2 rows and libxml2's rules for reports | `docs/dev/UPSTREAM-TRAY.md`, `docs/PUBLIC-ALPHA.md:643–650` |
| W2 | Add upstream's copyright line to the root licence | `LICENSE:3` |
| W3 | Package metadata: `description`, `homepage`, `license` saying "independent Lean 4 port of RefinedC" | `lakefile.toml`, `frontend/lakefile.lean` |
| W4 | Confirm or revert the relabelling of upstream's generated Coq (GPL-2.0-only, Apache-2.0) made on this branch | `NOTICE.md`, `tests/upstream-reference/README.md` |
| W5 | Whether the wording of two decision records is revised: "upstream's Caesium, perfected", "what Caesium gets wrong", "`RefinedC.Compat` is the port of upstream alone", "a donor bug" | `docs/dev/history/RELEASE-REMEDIATION.md:244–247`, `docs/dev/history/REFINEDC-ASSESSMENT.md:183` |
| W6 | Rename the status word `upstream-bug-fixed` (A1 is an upstream TODO) and the file `differential-filed.tsv` ("filed" means recorded here) | `scripts/upstream/census-caesium.py:10,299`, `scripts/upstream/differential-filed.tsv`, the ledgers that use the word |
| W7 | Ship upstream's `linux/LICENSE` (the kernel's file) in place of the FSF text, or say which text it is | `docs/licenses/GPL-2.0.txt`, `NOTICE.md` |

**C sources of the examples** (behind `scripts/check-frontend.sh`; keep line counts or regenerate)

| Id | What | Where |
|---|---|---|
| W8 | No "Adapted from RefinedC `2e89846b`" header; say what changed, including that the contracts are restated over a model (`fdsched.c` differs in 289 lines) | the 8 files of `RefinedCExamples/examples/scheduler/` |
| W9 | Headers cite `deps/refinedc/…` and "BSD: deps/refinedc/LICENSE", paths not in the public tree; cite upstream's path and `docs/licenses/RefinedC-BSD.txt`. "The original stays the Coq differential's input" is internal | 117 files, e.g. `RefinedCExamples/examples/binary_search.c:1`, `RefinedC/Caesium/lang.lean:2` |
| W10 | Headers cite a "class" in `NOTICE.md` that it does not have; point to `RefinedCExamples/linux/LICENSE.md` | `RefinedCExamples/linux/casestudies/pgtable.c:3`, `casestudies/page_alloc_find_buddy.c:7`, `pkvm/spinlock.c:3`, `pkvm/include/nvhe/spinlock.h:3` |
| W11 | Header names the module root `corpus` (now `RefinedCExamples`) and omits the added `rc::import spinlock_addition` line | `RefinedCExamples/linux/pkvm/spinlock.c:4,18` |
| W12 | "a Coq-specific proof incantation" of upstream's refold step: say "a Coq-specific step with no Lean counterpart" | `RefinedCExamples/linux/casestudies/page_alloc_find_buddy.c:24` |
| W13 | `dict_hash.c` carries only `dict.c`'s notice though it also holds macros of `include/private/dict.h` (MIT); add the pointer that `buffer_core.c` has | `RefinedCExamples/libxml2/surface/dict_hash.c:43–89` |
| W14 | The libxml2 side files are "written for this repository" in one place and "ported from an earlier Coq verification" in two; `dict_hash.c:20` cites `c6abac5d` with no repository named. Say whose the earlier development is and under what licence | `RefinedCExamples/libxml2/LICENSE.md:13`, `NOTICE.md:71`, `RefinedCExamples/libxml2/surface/README.md:85` |

**Lean sources: comments and docstrings**

| Id | What | Where |
|---|---|---|
| W15 | Upstream line citations a line or more off. Reproduce the list by comparing each docstring `file.v:N` with the line of the same name in `deps/refinedc`; about 78 of 1085. Clusters: about 20 in `syntax.lean` (1–12 off), about 24 in `definitions.lean:45–223` (1–2 early), `bitfield.lean:121–154`, `normalize.lean:171,231–243`, `NaiveSimpl.lean:29–37`, `mutable_map_extra.lean:373–686` (2–15 off), `spinlock_def.lean:120,319,334,344`, `challenge1_lemmas.lean:130` (312 for 290) | `RefinedC/Lithium/`, `RefinedC/Typing/NaiveSimpl.lean`, the named side files |
| W16 | `int.v:26` for 25, with quoted text that is not upstream's (`rtype _ := RType (int_inner_type it)`) | `RefinedC/Iris/IntType.lean:61` |
| W17 | `spinlock_proof.v:36–196` and `198–318` for `36–255` and `258–418` | `RefinedCExamples/linux/pkvm/spinlock/spinlock_proof.lean:41,120` |
| W18 | An error message prints "102" for the arm at `automation.v:103`; the same in the tray's row | `RefinedC/Typing/Automation.lean:176`, `docs/dev/UPSTREAM-TRAY.md` (the `typed_annot_expr` row) |
| W19 | `solve_goal` called "a stub failing closed"; it is implemented in `RefinedC/Lithium/solvers.lean:1212` | `RefinedC/Typing/Automation.lean:108,140,163` |
| W20 | "an upstream bug, parked for the user's ratification: the row and the tray": say "apparently a copy-paste slip upstream (`simpl_eq_0` for `simpl_eq_1`), mirrored unchanged, to be reported" | `RefinedC/Lithium/simpl_instances.lean:458–461` |
| W21 | Internal vocabulary in about 40 comment lines of about 25 files ("ratified", "the tray", "the 57", "[USER accepted …]", "the owner") | e.g. `frontend/RefinedCFrontend/AilToCoq.lean:1409`, `scripts/upstream/differential-filed.tsv:45,49`, `RefinedCExamples/EXPECTED-REFUSALS:5` |
| W22 | Citations of files of an unpublished project ("the CP68 application's `storage_extra.v`", `c6abac5d`) | `RefinedC/LeanSupport/PointerComparison.lean:7`, `RefinedC/Lithium/base.lean:311` |
| W23 | "Upstream has no tests of its own for these": std++'s `tests/tactics.v` tests `simplify_eq`; say it does not test these arms | `RefinedCTest/Lithium/solvers_tests.lean:10–11` |

**Frontend sources** (behind `scripts/check-frontend.sh`)

| Id | What | Where |
|---|---|---|
| W24 | "like for like … the same rejection sites with the same messages" of a file that departs in the default mode (D1, D2, the unary promotion, the const-cast and `Byte` refusals, the stricter analyses): say "in the upstream-compatible mode" | `frontend/RefinedCFrontend/AilToCoq.lean:25–28` |
| W25 | "the pinned Cerberus frontend/sources" for cerberus-lean: say "a pinned fork of Cerberus (cerberus-lean)" | `frontend/lakefile.lean:5,9,21` |
| W26 | An older cerberus-lean pin (`854aaeb65`) named in a comment and printed in an error message; the lakefile pins `3d07098b` | `frontend/RefinedCFrontend/AilToCoq.lean:36,178` |
| W27 | Usage text: "RefinedC's two extra analyses" means upstream's; add the independence sentence to the first line | `frontend/RefinedCFrontend/Driver.lean:27–49` |
| W28 | Add Pierre Weis and Xavier Leroy to the two file headers, as the OCaml originals name them (done in the directory's `LICENSE.md`) | `frontend/RefinedCFrontend/OCaml/Format.lean`, `Hashtbl.lean` |

**User-facing documents**

| Id | What | Where |
|---|---|---|
| W29 | "61 C files": 62 with `frontend/stubs.c` | `docs/upstream-baseline.md:59` |
| W30 | "the 34 upstream typing modules": 34 top-level files and 6 under `automation/`; the ledger has 40 sections and its header says 33 | `RefinedC/Typing/README.md`, `RefinedC/Typing/CORRESPONDENCE.md` |
| W31 | `adequacy.v` "(deferred, frozen)" while the README says `Adequacy.lean` is its port | `RefinedC/Typing/CORRESPONDENCE.md:64` |
| W32 | "257 are built" beside the table's "built 237 … stored 20": say "(20 of them from stored modules)" | `README.md` (the checks table) |
| W33 | "withdraws a class from four rows": four entries, one of them `*` for all of `btree.c` | `RefinedCExamples/README.md` |
| W34 | The list of upstream commands that are not available omits `cpp` and `clean` | `docs/SETUP.md:625` |
| W35 | Process codes in the ledgers and the baseline ("W7 restart", "run 4's checkpoint 22", "O4.9b", "R5 feature 2"); links to `../donor-baseline.md` are dead | the four `CORRESPONDENCE.md` headers, `docs/upstream-baseline.md`, `docs/dev/history/` |

**Development records**

| Id | What | Where |
|---|---|---|
| W36 | One status for every row: "not reported upstream"; "recorded" for "filed" (7 rows say "filing unconfirmed"; other rows use "filed" in other columns) | `docs/dev/UPSTREAM-TRAY.md` |
| W37 | Cut the tray to third-party findings: about 150 of 260 rows are notes of the earlier development. Remove duplicates (negative enumerator twice, `p -= n` twice, the null constant three times, two pairs of unsigned-arithmetic rows). Move `01-…-analysis.md`, an internal dispatch, to `history/` | `docs/dev/UPSTREAM-TRAY.md`, `docs/dev/upstream-tray/` |
| W38 | Three rows on non-wrapping unsigned arithmetic: upstream's documented typing restriction, not a finding | `docs/dev/UPSTREAM-TRAY.md` (the "nonwrapping unsigned arithmetic" rows) |
| W39 | Notes about libxml2 (not characterised here: they are no longer in the tree and have not been examined by a person) | removed from `docs/dev/UPSTREAM-TRAY.md` on 2026-12-09 |
| W40 | Notes about libxml2 (as W39) | removed from `docs/dev/UPSTREAM-TRAY.md` on 2026-12-09 |
| W41 | Notes about libxml2 (as W39) | removed from `docs/dev/UPSTREAM-TRAY.md` on 2026-12-09 |
| W42 | "Possible upstream RefinedC runtime flaw — CERB-ERRNO-PREPROCESSOR-GUARD": the header is Cerberus's runtime | `docs/dev/UPSTREAM-TRAY.md` |
| W43 | Layout rows ("false contract" for packed, atomic alignment, `float`/`long double` size): say false for GCC's LP64 ABI and cite Cerberus's `TODO:hack` (`ocaml_implementation.ml:206–212, 247–253`) and RefinedC's `FIXME` (`ail_to_coq.ml:348`) | `docs/dev/UPSTREAM-TRAY.md`, `docs/dev/RELEASE-EVIDENCE.md:234–241` |
| W44 | "Cerberus `03c8b4451`…" and other hashes and D-numbers that are cerberus-lean's; "Cerberus's build needs Bash 4" | `docs/dev/RELEASE-EVIDENCE.md:5–8,83,86–87,216,223–224,235,240,275`, `docs/dev/history/REHEARSAL-2026-12-03-MACOS.md:92` |
| W45 | "Native RefinedC also lost all eight" misplaced `rc::ensures`: add that the positions are ones upstream's `ANNOTATIONS.md:94–101` does not document | `docs/dev/RELEASE-EVIDENCE.md:33–34`, the tray's row |
| W46 | A1 described as what upstream "gets wrong" without its TODO | `docs/dev/history/RELEASE-REMEDIATION.md:244` (with W5) |
| W47 | "the pinned Cerberus driver defines programs that ISO C leaves undefined (…reads of uninitialised objects)": both are documented switch defaults of Cerberus, and an uninitialised read is undefined in ISO C only in some cases | `docs/dev/CERBERUS-ALIGNMENT-CHARTER.md:15–17` |
| W48 | Draft 01: "an empty `rc-project.toml` with `no_build = true` suffices" is false (upstream requires `coq_root` and an include setting); the quoted OCaml drops a line | `docs/dev/upstream-tray/01-refinedc-null-pointer-constant-conversion.md:14,43–54` |
| W49 | Draft 03: "Lean's own invariant: `sorryAx` from recovery is never silent" has no source | `docs/dev/upstream-tray/03-lean4-section-variable-silent-sorry.md:56–57` |
| W50 | Stale parity figures in the present tense: "247 of 296" twice, "206/296" (now 257 built, 205 by the counterpart of upstream's script) | `docs/dev/ENGINE-REDESIGN-CHARTER.md:15`, `docs/dev/history/AUTOMATION-WINS-PLAN.md:13`, `docs/dev/history/TACTICS-STATUS-RECORD.md:223` |
| W51 | "the only `optionalO` rule": there are several, one of them `optionalO`-to-`optionalO` | `docs/dev/AUTOMATION-ROADMAP.md:56–59` |
| W52 | The owner's earlier Coq libxml2 work called "upstream"; four axioms stated and six declarations tabulated | `docs/dev/history/TACTICS-STATUS-RECORD.md:99`, `docs/dev/history/SCHEDULER-DESIGN.md:26–36` |
| W53 | Commit of Cerberus missing from two rows whose line numbers hold only at `b9aeedcb4` | `scripts/upstream/differential-filed.tsv:50–51` |
| W54 | Worth reporting to RefinedC with the frontend findings: the comment on `≫` at `lang.v:326–328`, and `simpl_eq_1_sym` (`simpl_instances.v:295`) | the tray, when W1 is decided |

**Feature suite** (`tests/features`)

| Id | What | Where |
|---|---|---|
| W55 | Re-spell the two specimens with `0 <= n` and give `>=` in a negated branch its own case; the rows read "Lean proves, upstream blocked" for a reason that is not the loop exit | `cases.tsv` rows `control.loop_break`, `control.loop_continue`; `src/control/` |
| W56 | "Caesium overflow policy rejects upstream": the typing rule's side condition refuses; Caesium wraps | `cases.tsv` rows `arithmetic.unsigned_wrap`, `unsigned_underflow`; `src/arithmetic/unsigned_wrap.c` header |
| W57 | Notes that say "native RefinedC" or cite `ail_to_coq.ml` where Cerberus refuses or folds: `semantics.folded_plain_char`, `semantics.folded_atomic_alignment`, `atomics.qualifier_form`, `frontend.bitfield`, `frontend.complex`, `frontend.generic`, `frontend.vla`, `aggregates.union_literal`, `atomics.fetch_add` | `cases.tsv` |
| W58 | `semantics.flexible_member_alignment`: "the pinned Cerberus drivers" is cerberus-lean's vocabulary; Cerberus's Cabs-to-Ail drops the alignment and RefinedC's `size_of_struct` ignores member alignment | `cases.tsv` |
| W59 | `atomics.thread_fence` is "proof-stuck" upstream because the callee has no specification; add the note or annotate the callee | `cases.tsv` |
| W60 | CAS rows cite `examples/spinlock.c` and do not use its `atomic_bool` route | `cases.tsv` rows `atomics.cas_*`, `bool_cas_*` |
| W61 | "the x86-64 GCC target": upstream's Cerberus profile is `hafnium_aarch64-none-eabi`; the six figures are the same on both, so say "LP64 GCC targets" | `cases.tsv`, `COVERAGE.md:281` |
| W62 | Add "deliberate, as upstream's comments say" to the negative-shift case (`lifting.v:564`), "as upstream documents" to the call-order case, and "an evident slip (`e4` for `e5`)" to the CAS failure order | `COVERAGE.md:62–64,233–235,255–260` |
| W63 | A deleted test cited twice (`test_run.py`, removed in `fbac0cd4`); dated paragraphs out of order; a dangling link at line 16 | `docs/dev/history/FEATURE-SUITE-UPSTREAM-REVIEW.md:138`, `COVERAGE.md:16,346–347` |
