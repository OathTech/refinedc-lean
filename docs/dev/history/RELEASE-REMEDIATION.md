# Release remediation plan

Six independent reviews of `main` at `0fa1767a` (2026-11-26) assessed release
readiness: soundness of claims, fidelity of Caesium to upstream, separation of
Lean-specific extensions, proof idiom, honesty of the documentation, and what a
first-week user trips over. They worked by reading; nothing was built. This
plan records every finding with the action proposed for it. It supersedes
nothing in the [punch list](../../PUBLIC-ALPHA.md); items are folded into that list
as they are done.

Verdicts: the kernel-level story holds (no `axiom`, `sorry`, `native_decide`,
`implemented_by` or `@[extern]` in the library, tests, examples or frontend
Lean; the Caesium relations equal upstream's apart from A1 and B1; the search's
rule database is upstream's; generated proof scripts follow upstream's
template). The owner's sandboxed `lake check` passed on that commit
[USER 2026-11-26]: kernel accepts, axioms `propext`, `Quot.sound`,
`Classical.choice`. The documentation and the outside user's path are not
ready, and the source-level claim "this C function is verified" is stated more
strongly than it is established.

Each item has an identifier, the finding, the action, and how to tell it is
done. **Decision** marks an item that waits on a question in the last section.
Sizes: S is under an hour, M a few hours, L a day or more.

## A. Regressions from the 2026-11-26 cleanup (do first)

| Id | Finding | Action | Done when | Size |
|---|---|---|---|---|
| A1 | `RefinedCTest/Layering.lean` says `Library.lean` checks that it imports every module; that check was removed, so a new module can escape the declared-axiom scan and the layering test | Restore the check that every source file under `RefinedC/` is imported by `RefinedCTest/Library.lean` | A scratch module added under `RefinedC/` fails `lake build RefinedCTest.Library` | S |
| A2 | The checker labels every build failure `STUCK`, including a warning in a side file, because it builds with `--wfail`; the help text defines `STUCK` as an unclosed goal; a warning-only failure shows no location | Report a warning-only failure as a warning with its text and location; say in the help what `STUCK` covers; say when a goal is cut at 40 lines | A side file with an unused variable gives a row naming the warning | S |
| A3 | A refused translation removes the source's previous generated modules; undocumented | Keep the behaviour (stale modules for a source that no longer translates would mislead); state it in the help and `docs/SETUP.md` | Text present | S |
| A4 | `docs/SETUP.md` says the checker keeps caches under the project's `.lake/cache`; that code is gone | Remove the sentence | Text gone | S |
| A5 | References to deleted things: `scripts/probes/*` in `docs/dev/RELEASE-EVIDENCE.md` (reproduction commands), `scripts/README.md`, `.gitignore`, `docs/dev/history/AUTOMATION-FRONTIER.md`; `--automation-diagnostics` in `scripts/README.md`, `RefinedC/Search/README.md`, `RefinedC/Search/STATUS.md`, `RefinedC/Tactics/STATUS.md`; `--upstream-order` and the registration-order report in `docs/UPSTREAM-REPORTS.md`, in `RefinedC/Lithium/base.lean`'s docstring and in the generated header of `RefinedC/Typing/UpstreamOrder.lean` (change the generator, regenerate) | Point the reproductions at `tests/cli/test_*.py`; delete the rest | `git grep` for the three names finds nothing outside `docs/dev/history` | S |
| A6 | READMEs that misdescribe today's scripts: `examples/README.md` (says `project/check.sh` runs `lake check`), `tests/README.md` (feature runner's own tests), `tests/cli/README.md` (lists three suites of six), `docs/README.md` (promises a false-result step in setup), two links to `SETUP.md#minimal-consumer-check` | Correct each | Dead-link script finds none of these | S |
| A7 | Absolute include directories in `rc-project.toml` are prefixed with the project root | Treat absolute paths as `-I` does | A test with an absolute `include` passes | S |
| A8 | The first `check` in a fresh project fetches and compiles everything with its output in a log; a failure there reads as "the spec module does not build" | Print a line before each Lake build naming the log; when the base build fails before any module of the source is compiled, say that the package's dependencies did not build | Message visible on a deliberately broken requirement | S |
| A9 | `examples/libxml2/check.sh` greps for a `checked` row the checker does not print, and runs its own `leanchecker` and `#print axioms` | With the libxml2 session's conversion (already owed): reduce to pin check, negative controls, coverage comparison, drift | Script holds no replay or axiom listing | M |

## B. Blockers for a pre-alpha release

| Id | Finding | Action | Done when | Size |
|---|---|---|---|---|
| B1 | A known false checked theorem is open and the README does not name it: `#include <limits.h>` then `#if INT_MAX >= 2147483647` takes the wrong branch (the pinned header's limits are identifiers the preprocessor reads as zero); `__INT_MAX__` and `__LP64__` behave the same under `-undef` | Now: name the case in the README's warning. Then: land a refusal of `#if`/`#elif` conditions that mention limit or target macros (`wip/limit-conditions` holds an attempt) with a control in `tests/cli` | README names it; the control fails closed | S + M |
| B2 | The README says that under adequacy's premises "Caesium takes no bad step before the matching return". `function_adequacy` is referenced only by its own proof and by the test that it exists; no generated `type_<f>` is connected to it; upstream's `tutorial/adequacy/adequacy.v` is not ported; `RefinedC/Adequacy/Proof.lean` and `Statement.lean` cite modules of the parent repository (`CaesiumReadout.*`) | Now: reword the README to say what a checked theorem is (the typing judgement in the port's logic) and that adequacy is proved as a theorem but not instantiated for any example. **Decision** (Q3): port one closed instance into `RefinedCTest`. Remove the dangling citations either way. Done: `RefinedCTest/Adequacy/Function.lean` applies `function_adequacy` and `int_readout` to the generated `type_add1`; `RefinedCTest/Adequacy/Tutorial.lean` applies `refinedc_adequacy` to the generated theorems of `examples/mpool_simpl.c`, the nearest closed program to upstream's tutorial (whose `talloc` and `t03_list` `test` are unproved here); the citations in `RefinedC/Adequacy` are gone. The same parent-repository names remain in the `CORRESPONDENCE.md` ledgers and two regression headers (E4) | README accurate; with the instance, a test applies `function_adequacy` to a generated theorem | S + L |
| B3 | The path `init` → `check` → `lake check` in a project of one's own has never been run. `init` writes the checkout's `origin` and local `HEAD`: a private remote, an unpushed commit or a dirty tree gives a failed fetch or a library that differs from the frontend. Frontend setup clones `OathTech/cerberus-lean` and `OathTech/lem-lean`; nobody has confirmed they are public | **Decision** (Q1) on the repositories. Then rehearse the walk-through from a fresh anonymous clone, timed, and fix what breaks. `init` warns when `HEAD` is not on a remote-tracking branch or the tree is dirty; `check` warns when the project's pinned revision differs from the tool's | A recorded rehearsal with times; the two warnings have tests | L |
| B4 | No platform or resource statement: a checkout with dependencies is about 16 GB; no build times; Linux only in practice (bash 4.4+, GNU `sed`, `bwrap` for `lake check`); opam 2.5.2+; default memory cap 40 GiB mentioned only in passing | A "Requirements" section at the head of `docs/SETUP.md` and one line in the README, with figures measured in the B3 rehearsal | Section present with measured figures | S after B3 |
| B5 | `NOTICE.md` names directories that no longer exist (`Caesium`, `CaesiumIris`, `corpus`, `CaesiumRegressions`, `RefinedCLibxml2`) and omits Mathlib and the frontend port. GPL-2.0-only Linux-derived C under `RefinedCExamples/linux/` is built into the BSD-labelled library beside side files labelled BSD, and the README does not say the tree holds GPL files. `mpool.c` is Apache-2.0 and no Apache-2.0 text is shipped. Generated Lean derived from GPL or Apache C carries no notice | Rewrite `NOTICE.md` against the present layout; add `docs/licenses/Apache-2.0.txt`; state in the README which directories carry other terms. **Decision** (Q2) on the Linux-derived examples. **Done** on `release/licences` (decision 2): the notice, a `LICENSE.md` in each directory with other terms, the Apache-2.0 and OCaml texts, the README paragraph, and a `notice` line in the checked-in generated modules. Left for the owner: the BSD labels in the headers of the Linux side files and `types.h`, and the terms of the OCaml transcriptions (`docs/PUBLIC-ALPHA.md` section 4) | `NOTICE.md` paths all exist; decision recorded | M |

## C. Guards on the claims

| Id | Finding | Action | Done when | Size |
|---|---|---|---|---|
| C1 | Nothing in the trust check pins A1 or B1. No test mentions `ModOp` or `ShrOp`; the ledger cites a witness module `ScalarRemainderBoundary` that does not exist; the statement comparison records `ArithOpII` as `different`, and a recorded difference is never red | Kernel-checked examples in `RefinedCTest`: `INT_MIN % -1` has no `eval_bin_op` result at `i32`; `-7 >> 1 = -4`; `INT_MIN >> 31 = -1`; a negative shift count is stuck. Compare `ArithOpII` with a recorded normal form | Examples build; changing either rule fails them. Done except the normal form: `RefinedCTest/Caesium/BinOpDepartures.lean` states each arm's whole condition for `eval_bin_op` (`mod_iff`, `shr_iff`) with the examples as instances, and is in the trust check. The statement comparison still records `ArithOpII` as `different` and keeps no normal form; the `ScalarRemainderBoundary` citation is replaced | S |
| C2 | `step_sound` is one-step soundness: no completeness, no theorem about `run`, single-threaded, hooks are not Caesium steps. When the allocator guard fails the stepper reports stuck where Caesium takes `AllocFailS`; the same for a call when stack allocation fails | Return an allocation-failure outcome from the stepper in those two cases; state the theorem's scope where the stepper and the differential's "stuck" classes are described | Stepper distinguishes the outcome; text present | M |
| C3 | The statement comparison compares lemma statements and step-relation constructors in full, and for definitions only their types: the bodies of `val_to_Z`, `mem_cast`, `heap_update`, `subst` and the like rest on reading | Say so in `docs/UPSTREAM-REPORTS.md` and the punch list | Text present | S |
| C4 | The headline check is by name: redefining `FunctionAdequacy := True` leaves it green. Up to 56 example proofs can be dropped with the build green (`Examples.lean` requires 200 of 256) | State each headline's type in the test (an `example : <statement> := <name>` fails when the statement changes). Compare the imported proof modules with the committed table of D1. Done for the adequacy headlines: `RefinedCTest/Adequacy/Statements.lean` writes out the four statements and the definitions under them (`Stuck`, `Return`, `SafeUntilBoundary`, `realises`, `erase`, …), and the two instances derive concrete facts through them. Not done: the stepper's headlines (`step_sound`, `step_wf`, …) are still checked by name, and the comparison of proof modules with D1's table | Changing a headline statement fails the test | S |
| C5 | Assumed contracts (trusted, skipped, declared-only callees) appear as hypotheses of a caller's theorem and in the per-function table, but the table does not link them to callers; `translated|inlined` and `translated|none` rows are dropped without a line | Print the dropped rows; list each function's assumed callees | Table shows them | M |
| C6 | `entryOccurrence` in `RefinedC/Adequacy/CloneBoundary.lean` is used by no definition, so the adequacy statement quantifies over it vacuously | Remove it from the statement or use it | Statement has no unused binder | S |
| C7 | Pointers are stored most-significant byte first and integers least-significant first, as upstream's `val.v` does; upstream's comment says the opposite and the port copies it. Reading a stored pointer at integer type gives the byte-swapped address. Not traced: whether a typing rule can observe it | Keep the model. Correct the comment, add a ledger row and an entry in `docs/dev/UPSTREAM-TRAY.md`, add a line to the target statement. Trace `mem_cast`/`val_to_bytes` uses in `RefinedC/Typing` | Text present; trace recorded | M |

## D. Counting and labelling

| Id | Finding | Action | Done when | Size |
|---|---|---|---|---|
| D1 | Three parity figures circulate (206 + 5 in `CLAUDE.md`, 247 in the README, 250 imported from upstream directories) and none is reproducible; `docs/upstream-baseline.md` does not sum to its headline and has stale rows (scheduler "0 of 20", `paper_example_2_2` "0 of 1") | One checked-in table, a row per upstream theorem: imported or open, and the route (upstream's script with unmodified holes; Lean-native hole; addition imported; manual; re-verified under a changed contract). `scripts/reports/proof-schedule.py` checks it against `RefinedCExamples.lean`. **Decision** (Q4) on what the README says meanwhile | Table checked by the report; README figure computed from it | M |
| D2 | The scheduler's 20 proofs are a re-verification: contracts parameterised by a model in place of upstream's four axioms, changed loop invariants, two proof files with no upstream counterpart, seven Lean-only simplification instances and two Lean-only subsumption rules steering the search | Class them as such in D1; say so in `RefinedCExamples/README.md` | Table and README agree | S |
| D3 | 26 theorem-scoped `maxHeartbeats` raises, disclosed in no document a user reads and not listed in `CLAUDE.md`. Reasons without a measurement: 8,000,000 (`xmlBufShrink`), 6,400,000 (`xmlDictHashName`), 1,000,000 (`xoroshiro64ss`). Two with about 5% headroom (`fds_init`, `check_channels`). Trivial bodies need two to three times the default (`slab_init`, `lock.c:increment`). 17 of the 46 open functions are plain timeouts that nobody has retried at a higher budget | Tell users in `docs/SETUP.md` that a first real function may time out and how to set a budget. Measure the three unmeasured figures or mark those functions open (measured 2026-11-27: they close at 6,000,000, 6,400,000 and 500,000 and are budgeted 8,000,000, 8,000,000 and 700,000). **Decision** (Q8) on a ceiling. Retry the 17 at 400,000 and 800,000 and record the result | Section present; every raise has a measured reason | M |
| D4 | Two Lean additions are always on under every proof: `RefinedC.LeanSupport.List` (a `List.reverse_cons` rewrite) and ground-bound preparation at the head of every `lia` call. Neither shows as an import. `spinlock_addition.lean` may now be redundant | **Decision** (Q9): make the rewrite opt-in, or state both as defaults in the README. Measure by building the examples with each disabled. **Done** on `extensions/opt-in-support`: both are opt-in modules and the measurement is below the table; the 14 proofs are `RefinedCExamples/SUPPORT-NEEDED.tsv`, which the table of D1 reads | Decision recorded; measurement in the table of D1 | M |
| D5 | `LeanSupport` holds three kinds of thing: Lean-forced infrastructure (the `li_instance` attribute, a name-clash shim), always-on adaptations (D4), and opt-in new typing rules (`PointerComparison`). `RefinedCTest/Layering.lean` does not test that boundary and does not look at imports outside `RefinedC.*` | Say in each module's header which kind it is; have the layering test assert that `import RefinedC` does not reach Mathlib and that only listed modules register rules without an upstream position | Test fails on an unlisted unpositioned registration | M |
| D6 | Additions under port-style headers: `RefinedC/Typing/DirectAccess.lean` and `InstalledFunction.lean` open "FOLLOWED: RefinedC …" and hold theorems with no upstream counterpart; the six `*Extras.lean` modules are upstream ports under a name that reads as extra; stale headers ("search is deferred") in `OwnExtras`, `OptionalExtras`, `ProgramContext`; about 130 ledger rows whose Lean name differs from upstream's with no citation at the declaration | Correct the headers; add the upstream name beside renamed declarations in the Iris layer | Headers say port or addition truthfully | M |
| D7 | `import RefinedC` defines the tactic `done` as stdpp's closing solver, unscoped, and installs about 250 unscoped notations and tactic words (`eauto`, `!!`, `@@`, `<[k := v]>`). Inferred from source; a one-line elaboration confirms | Confirm. Document for side-file authors in `docs/SETUP.md`. **Decision** (Q10) on scoping | Text present | S (+ L if scoped) |
| D8 | Annotation holes rewritten with different hammers: `set_solver` became `liAllGoals (simp_all <;> omega)`; `multiset_solver` became a goal-specific alternation; about fifteen `// FIXME … a stand-in` holes in `btree.c` and `mutable_map.c`; `challenge1.c` holds Coq-syntax tactic text (its functions are listed open) | Mark each rewritten hole in D1's route column. **Decision** (Q7) on counterparts for `set_solver` and `multiset_solver` | Table marks them | S |
| D9 | `RefinedCExamples/libxml2/surface/` holds 311 lines of bespoke metaprogramming for one function behind the three largest budgets, and side files its README calls unused | **Decision** (Q11): trim to what is used, or move out of the default examples. Trimmed on `examples/libxml2-surface-tidy`: the buffer side files go from 1,337 lines in seven files to 551 in six, the tactic file from 311 lines to 154 (`bc_shrink_tail` alone); the two proofs take as long as before | Decision recorded and applied | M |
| D10 | Engine seams tuned to the corpus: `simpl` unfolds only constants under the port's namespaces; `naive_solver` refuses on `∧`/`∨` hypotheses, `∨` goals and non-dependent implications; `eauto` refuses goal heads by a string list of last name components; `lia` is `grind only [lia]` then `omega`; `set_unfold` is unported; `Search/Hint.lean` lists pre-rename module prefixes | Document as known limits in `docs/SETUP.md`; fix the prefix list. The rest belongs to the engine thread (Q7) | Limits listed | S |
| D11 | Exceptions not in `CLAUDE.md`'s list: `synthInstance.checkSynthOrder false in` on three more `mutable_map_extra.lean` instances; `linter.iris.dupNamespace false in` on hand-written `spinlock_def.lean`; `allowUnsafeReducibility true in` twice in `RefinedCTest/Search/Probes.lean`; all the heartbeat raises | Add them to the list with their reasons (a change to `CLAUDE.md`: proposed here) | List complete | S |
| D12 | Library proof blemishes: `find_place_ctx_correct` 174 lines against Coq's 36 (one block per context item); `find_expr_fill_correct` 78 against 7; `wp_deref` 103 against 35; `wp_cas_fail`/`wp_cas_suc` four near-identical inversions; "`Forall2` implies equal lengths" proved privately five times; `ranked2_elim` declared twice; about 600 lines in `RefinedC/Iris` with no consumer | After release: factor the repeated blocks; remove or justify the unused material | — | L, not for alpha |
| D13 | Each of 42 side files is committed twice (beside the C source and in the generated directory); the copy beside the source is never compiled; errors point at the copy | **Decision** (Q12): keep sources inside the library directory and stop copying, or keep copying | Decision recorded | M |

## E. Documentation

| Id | Finding | Action | Done when | Size |
|---|---|---|---|---|
| E1 | "The frontend is in no proof's trust chain" is true of the kernel and misleads about the user's question: the frontend, the host preprocessor and Cerberus decide which program the theorem is about. The README lists neither the trusted base nor the target (LP64, little-endian integers, unsigned plain `char`, B1's arithmetic shift, `-undef`, the forced macros) | A "What is trusted" paragraph and a target statement in the README | Present | S |
| E2 | A1 and B1 are named in the README and not explained; links to them from two ledgers are dead; unsigned plain `char` appears only in `docs/SETUP.md` | One sentence each in the README; fix the links | Present | S |
| E3 | Per-directory documents use the pre-reorganisation identity: titles `# CaesiumAdequacy`, `# CaesiumTyping`; `RefinedC/README.md` describes packages that do not exist and cites commits not on `main`; `RefinedC/Adequacy/README.md` describes a deleted census; `CLAUDE.md` cites `CaesiumRegressions/Differential/T01Basic` and `RefinedCFrontend/LEAN-PRINTER.md` | Rewrite each to the present layout (paths in `CLAUDE.md` corrected; a change to that file: proposed here) | No README names a package that does not exist | M |
| E4 | `STATUS.md` files and the ledgers cite about 100 paths that do not exist (`Tests/Probes.lean`, `docs/OBLIGATIONS.md`, dated notes, `scripts/gate/*`, `CaesiumReadout/*`) and carry process codes throughout | Repoint the test paths; remove citations of documents not in the tree; leave ledger rows that the statement comparison parses byte-identical in their parsed columns | Dead-link and dead-path scripts are clean outside `docs/dev/history` | M |
| E5 | Process residue outside Lean: header comments in 61–67 C sources and headers; about 40 user-visible error strings with internal codes ("inventory W2", "(F3)", "(D8)", section numbers of missing documents), some asserted by tests; `scripts/setup-cerberus-dep.sh`, `semantics-pin.env`, `env.sh` | Clean the C comments (regenerating the corpus, since locations move). Reword the messages together with the tests that match them | `git grep` for the codes finds nothing in strings or C comments | M |
| E6 | `docs/PUBLIC-ALPHA.md` is stale in places: "nothing checks for new warnings" (the build uses `--wfail`); "`init` fails for an SSH clone" (handled); one "Open" bullet narrating three days; no single revision for its status; the owed sandboxed `lake check` | Rewrite against `main`, record the sandboxed run, fold this plan's open items in | Each "Open" item is open at the stated revision | M |
| E7 | Process documents presented as current: `docs/dev/history/HANDOFF.md`, `docs/dev/EXTRACTION.md`, `docs/dev/history/MATHLIB-INTEGRATION.md` (names modules that do not exist), `docs/upstream-baseline.md` (cites deleted scripts), `docs/dev/CERBERUS-ALIGNMENT-CHARTER.md` (describes modes that do not exist as if they did); `docs/dev/UPSTREAM-TRAY.md` holds unfiled claims about upstream | **Decision** (Q13): which documents the alpha presents, and which move to `docs/dev/history` | `docs/README.md` lists only current documents | M |
| E8 | No support statement, CONTRIBUTING, issue guidance or CI; `AGENTS.md` and `CLAUDE.md` address agents and are linked as "build and trust checks" | One README paragraph: support level, where to report, that the pins are exact. **Decision** (Q13) covers the two agent files | Present | S |
| E9 | `refinedc-lean help` lists what differs from upstream by removal only; the additions are not flagged: `rc::skip_body`, `--heartbeats`/`--recdepth` and the `[lean]` keys, `--verify`, `--out`, `--module-root`, Lean in `rc::tactics`, `rc::import` of a Lean module. No porting guide for a RefinedC user; `RefinedC/Caesium/COUNTERPART-DICTIONARY.md` is not linked | An "Additions" list in the help; a short "Coming from RefinedC" section in `docs/SETUP.md` linking the dictionary | Present | S |
| E10 | Smaller: `docs/SETUP.md` runs `lake exe cache get` before sourcing `env.sh`; the README says `lake build` where the check runs `--wfail`; the ported upstream commit is not in the README; `init` does not say to commit `lake-manifest.json`; `clean` takes one file where `check` takes many; heartbeat budgets match on base name only; cross-file side imports need dependency order; `coq_root` is kept for upstream compatibility and nothing says so | Fix each | — | S |

## F. Naming

| Id | Finding | Action | Size |
|---|---|---|---|
| F1 | Module paths are `RefinedC.*`; namespaces are `Caesium`, `CaesiumIris`, `CaesiumLithium`, `CaesiumTyping`, `CaesiumLithiumSearch`, `CaesiumLithiumTactics`, `CaesiumAdequacy`, `CoreCaesium`, `CaesiumRegressions`; `BadClone` and `CloneBoundary.lean` remain; module file names keep Coq casing | **Decision** (Q6). If renamed: one scripted pass, generated modules regenerated, one full check | L |

## Order of work

1. A (regressions) and the README parts of B1, B2, E1, E2 that need no decision: in progress on `release/remediation`.
2. C1, C3, C4, C6, D11, E6, E9, E10: small, no decision needed.
3. B3 with B4 (the rehearsal), once Q1 is answered.
4. D1 with D2, D3, D8 (the per-proof table), then the README's figure.
5. The items behind decisions, as each is made.
6. E3, E4, E5 (stale identity and residue), after F1 is decided, so that the text is rewritten once.

## Open questions

### D4, as measured

Decision 9 [USER 2026-11-26] applied: `import RefinedC` no longer brings in `RefinedC.LeanSupport.List`, and the `lia`
counterpart runs `RefinedC.Tactics.lia_prepare_ref` (by default nothing) where it called the ground-bound preparation;
`RefinedC.LeanSupport.GroundBounds` registers the preparation there when imported. A source asks for either with
`//@rc::import <List|GroundBounds> from RefinedC.LeanSupport (for proofs only)`.

Measured 2026-11-26 by `lake build --wfail` of the whole package with neither imported anywhere: every module of the
library and of `RefinedCTest` builds (the two tests of the additions import them by name), and 14 of the imported example
proofs stop. Each builds again once its source imports the one module named here; none needs both, and none failed to
come back.

| Source | Needs `List` | Needs `GroundBounds` |
|---|---|---|
| `tutorial/t03_list.c` (and its copy in `examples/project`) | `reverse`, `rev_append` | |
| `examples/reverse.c` | `reverse` | |
| `tutorial/VerifyThis/t04_loops.c` | `reverse_2` | |
| `examples/tagged_ptr.c` | | `tag_of`, `tag` |
| `linux/casestudies/pgtable.c` | | `BIT`, `GENMASK`, `FIELD_GET`, `FIELD_PREP` |
| `examples/scheduler/src/fdsched.c` | | `priority_level_set`, `priority_level_clear`, `highest_pending_priority` |
| `libxml2/surface/dict_hash.c` | | `xmlDictHashName` |

Four proofs need `List` and ten need `GroundBounds`; these 14 are proved with Lean support and are not "as upstream
proves them". Every other imported example proof builds with neither. The import is per source, so the other proof
modules of these seven sources import the module too without needing it. `fdsched.c` is a source the frontend refuses
(`RefinedCExamples/EXPECTED-REFUSALS`), so its stored proof modules cannot be regenerated: the import line was added to
the source and, by hand, to the three stored modules that need it.

In `tests/features` seven cases recorded `proved` stop without the additions and are proved again with the import
under `REFINEDC_LEAN`: `arithmetic.signed_widen`, `arithmetic.unsigned_widen`, `workflows.tag_roundtrip`,
`workflows.symbolic_field_get`, `workflows.symbolic_field_prep`, `workflows.descriptor_aligned_update`
(`GroundBounds`) and `workflows.reverse_exact` (`List`). The two widening casts show the size of the gap: without
`GroundBounds` the `lia` counterpart does not prove that an `int` fits a `long`, because it reads `max_int i32` and
`max_int i64` as opaque terms where upstream's `lia` evaluates them. `cases.tsv` says so on each row.

`spinlock_addition.lean` is not made redundant by `GroundBounds`. With the module imported into `spinlock_proof.lean`
and the addition's line removed, upstream's tail leaves three goals (`owner + 1 ≤ max_int u16` twice,
`owner + 1 ≠ NO_TICKET`), and `liLia` closes none of them: each needs the value of `NO_TICKET`, which abbreviates
`max_int u16`, and the preparation rewrites only terms whose head is `max_int`, `min_int` or `Z.pow`. The addition stays.

Reproduce: remove the import lines from the sources above, regenerate (`scripts/reports/corpus-drift.sh --refresh
<source>`) and run `lake build --wfail`; `python3 tests/features/run.py --backend lean --compare` for the cases.

Answers are recorded here with [USER date] as they are given.

1. Are `OathTech/cerberus-lean`, `OathTech/lem-lean` and this repository to be publicly fetchable at release, and from which URL does `init` pin the library? (B3)
2. The GPL-2.0-only Linux-derived examples under `RefinedCExamples/linux/`: drop them from the alpha, move them to a separately licensed directory outside the default library, or keep them pending a legal reading? (B5)
3. Adequacy: port one closed instance (upstream's `tutorial/adequacy`) into the tests before release, or release with the README stating that adequacy is not instantiated? (B2)
4. The parity figure: remove it from the README until the per-proof table exists, or keep a dated figure? (D1)
5. B1 (arithmetic right shift of negative values, where upstream is stuck): keep as the default and present it as a target assumption beside LP64 and unsigned `char`, or make it opt-in? (review of fidelity)
6. Namespaces: finish the rename before release (`CaesiumTyping` and the rest under `RefinedC.*`, `CoreCaesium`, `BadClone`), or keep them and document the mapping? (F1)
7. The engine freeze: allow, ahead of the redesign, counterparts for `set_solver` and `multiset_solver` and a `simpl` that unfolds side-file definitions, or hold everything for the redesign? (D8, D10)
8. Heartbeat raises: set a ceiling above which a function is listed as open and slow, and at what figure? (D3)
9. The two always-on Lean additions (`List.reverse_cons` rewrite, ground-bound preparation in `lia`): make the rewrite opt-in, or ratify both as defaults and say so? (D4)
10. Notations and tactic words installed by `import RefinedC` (`done` included): document only, or scope them before release? (D7)
11. `RefinedCExamples/libxml2/surface/`: trim to what is used, or move out of the default examples? (D9)
12. Side files: stop copying by keeping C sources inside the library directory, or keep the copy? (D13)
13. Which documents the alpha presents: do `docs/dev/history`, `HANDOFF.md`, `UPSTREAM-TRAY.md`, the charters, `AGENTS.md` and `CLAUDE.md` ship as they are, move, or stay out of the published tree? (E7, E8)
14. The macros forced on every project (`DEBUG`, `MAX_CPUS=4`, `MAX_VMS=2`, `HEAP_PAGES=10`, upstream's Hafnium defaults): move them into the corpus's own project file? (review of user hazards)
15. A run that states no theorem exits 0 [USER 2026-11-26]: also print the warning as the last line of stdout, and add `--require f,g` to fail when named theorems were not built? (reviews of soundness and user hazards)
16. The false-contract controls in `tests/cli`: make them a blocking check for frontend changes before release, or keep them as a report? (review of soundness)

## Decisions

[USER 2026-11-26], by question number:

1. The three repositories will be publicly fetchable; `init` pins the `OathTech` URL.
2. Material under other licences stays, with its licence stated where it sits (a licence file in the directory, a README sentence, `NOTICE.md`). Generated code needs a notice only where it is checked in, which the corpus's generated modules are. The repository's own licence is BSD-3-Clause. Carried out with a project setting, `notice = ["<path prefix> <text>"]` in `rc-project.toml`, which the checker passes to the printer [AGENT 2026-11-27].
3. Port one closed adequacy instance before release.
4. Remove the parity figure from the README until one can be computed from the tree.
5. B1 is an extension and goes behind Caesium's configuration. The extension is the default; a compatibility setting, off by default, turns it off and gives upstream's rule (settled [USER 2026-11-26/27], replacing the first form of this decision, which had the extension off by default). A1 is not an extension: it corrects upstream behaviour the project does not want to mirror, and stays as it is, documented.
6. Finish the namespace rename before release. A table of old and new names goes to the owner before the pass is run.
7. Try the tactic counterparts ahead of the redesign (`set_solver`, `multiset_solver`, a `simpl` that unfolds the checked project's definitions), measured against the open-stops table. In progress on `automation/solver-counterparts`.
8. No ceiling on heartbeat raises for individual examples: a raise there, with a measured reason, is acceptable. A raise in the library or the tactics is not.
9. Every Lean addition or change is opt-in: the `List.reverse_cons` rewrite and the ground-bound preparation in `lia` included.
10. Scope the notations and tactic words `import RefinedC` installs, in the same pass as the rename.
11. Tidy `RefinedCExamples/libxml2/surface/` and keep its four theorems kernel-checked [USER 2026-11-27]: the side files are trimmed to what those theorems and the example project use, and the rest is on the archive branch.
12. Stop copying side files: a side file lives in the generated directory, as upstream's does.
13. Process and agent-facing documents stay in the repository but move out of the path where a user looks for documentation. `CLAUDE.md` stays at the root, tidied; the tidied text is a proposal to the owner.
14. The forced macros are project settings: a `define` key in `rc-project.toml`, set in the corpus's project file, absent from what `init` writes.
15. A run that states no theorem exits 0, prints its warning as the last line of stdout as well, and `check` gains `--require f,g`.
16. The false-contract controls are a trust surface and block frontend changes: a named gate (frontend build and `tests/cli`).

Also [USER 2026-11-26]: `libxml2/executable-contract` is still in development and is not to be landed yet. Order of work agreed: regressions and README; the rename with the scoping, as one pass; extensions opt-in; the adequacy instance; the solver counterparts; the rehearsal of the first-project path last.

Rename table, approved [USER 2026-11-26]: namespaces become their module paths (`Caesium` → `RefinedC.Caesium`, `CaesiumIris` → `RefinedC.Iris`, `CaesiumLithium` → `RefinedC.Lithium`, `CaesiumTyping` → `RefinedC.Typing`, `CaesiumLithiumSearch` → `RefinedC.Search`, `CaesiumLithiumTactics` → `RefinedC.Tactics`, `CaesiumAdequacy` and `CoreCaesium` → `RefinedC.Adequacy`, `CaesiumRegressions` → `RefinedCTest.Regressions`); the frontend package's `RefinedCFrontend` and `CaesiumHarness` are unchanged. In the adequacy statement `BadClone` → `Stuck`, `CloneCfg` → `Cfg`, `CloneActivation` → `Activation`, `CloneReturn`/`CloneExit`/`CloneBoundary`/`ClonePrefix`/`CloneSteps` lose the prefix, `SafeCloneUntilBoundary` → `SafeUntilBoundary`, `cloneReturn_is_step` → `return_is_step`, `CloneBoundary.lean` → `Boundary.lean`; the unused `entryOccurrence` field goes (C6). Module file names in Coq casing, upstream's declaration names and test-local namespaces stay. The notations and tactic words are scoped in the same pass.

## Status

As of 2026-11-26, on `main`:

- Done: A1–A8; B1's README part; B2's README part; C6; D11's rule change (tactic counterparts allowed when measured); F1 (namespaces, the adequacy vocabulary, scoped syntax, with D7); decisions 4, 14, 15 and 16; the `set_solver`, `set_unfold`, `multiset_solver` counterparts and the `simpl` rule (decision 7: 46 open proofs became 38); external source trees named by a label in generated modules.
- The owner's sandboxed `lake check` passed on `c8372b7e` [USER 2026-11-26]: kernel accepts; axioms `propext`, `Classical.choice`, `Quot.sound`.
- In progress on branches: the opt-in proof support (D4, decision 9); the adequacy instance (B2, C4, decision 3).
- On `semantics/b1-config`, not landed: B1 as the configuration field `arithmetic_shift_right`, on in the default configuration and off in `compat_config` (decision 5); the tests of C1. The compatibility build was measured once (the library, tests and example proofs build, except the test's assertion that the default provides the extension, and the proof of `sar` in `examples/project`, which stops at upstream's `0 ≤ x`; as intended).
- Done: side files in the generated directory (decision 12); process documents moved to `docs/dev` (decision 13); the per-proof table (D1, with D2 and D8: `RefinedCExamples/PROOFS.tsv`, computed by `scripts/reports/proof-table.py`); licence labels (B5, decision 2). Not decided: the header labels of the Linux side files and the terms of the OCaml transcriptions.
- On `examples/libxml2-surface-tidy`, not landed: decision 11 and D9 (the side files of `RefinedCExamples/libxml2/surface/` trimmed to what is used), and the three budgets of D3 that had no measurement.
- Not started: the rehearsal (B3, B4).
- Found since: the rename costs marginal proofs a few percent of their heartbeat budget (two measured raises); the cause is not known.

As of 2026-12-01, on `main` at `438ec2fb` (checked by reading the tree; nothing was built, and the current list is the [punch list](../../PUBLIC-ALPHA.md)):

- Done since the status above: B1 (the refusal of conditions on limits and target macros, with its control); B2 and C4's adequacy part (`RefinedCTest/Adequacy`); B5; C1 (`RefinedCTest/Caesium/BinOpDepartures.lean`); C2 (`RefinedCTest/Caesium/ExecAllocFailure.lean`); C7's trace (`RefinedCTest/Caesium/PointerBytes.lean`); D1, D2 and D8 (the per-proof table: 257 of 296 built, 205 of them by upstream's script); D9; E5 for C comments, script headers and messages (`1c5db421`, `8ff8e6d2`, `004a563b`).
- D3: every raise was measured again (`8a0a5313`). 22 remain, where the finding counted 26, each about 27% above the highest figure at which its proof stopped. Not done: the sentence for users in `docs/SETUP.md`; the open proofs that stop on the limit have no recorded retry.
- D11: `CLAUDE.md` lists the exceptions that stand (`438ec2fb`). Beyond the finding, the linter options on generated theorems are gone: the generated script is the library tactic `generated_proof_script` with the hints as a list (`2894053f`, `77703339`), unused hints are a warning (`029035bc`, `3571fb93`), and the synthesis-order options went from 29 to 7 (`8b02246a`, `db841947`, `3d89df3f`).
- D4 and the configuration field for B1 were replaced by the design of the last section: two library roots and one project switch (`5db96321`, `d58272c0`, `8e9fdaf8`).
- Of the items "open before release" in the rules section below, the tidied `CLAUDE.md` is done (`548f0962`, `438ec2fb`); the terms of the OCaml transcriptions and the copyright line are not decided.
- Not done: A9 (the conversion is on `libxml2/executable-contract`, not landed); B3 and B4 (the rehearsal has not been run); C3 beyond its text; C5's link from a theorem to the contracts it assumed; the stepper's headlines in C4; D12; E5 for the ledgers.
- The owner's last recorded sandboxed `lake check` is on `037ba763` (2026-11-27); a run on the release revision is owed.

## Rules for the findings of 2026-11-27/28

[USER 2026-11-28] Three rules settle what the tyre-kicking of the candidate found:

1. The port matches upstream RefinedC, except where upstream has an unambiguous bug. A difference between the Caesium model and C is not such a bug: it stays as upstream has it and is documented.
2. Quality-of-life fixes that have no trade-off are made.
3. The documents are kept honest and current.

Rulings under them, [USER 2026-11-28]:

- Preprocessor conditions on names the preprocessor cannot evaluate are an unambiguous bug: such a source is refused.
- Unary `+`, `-` and `~` on an operand narrower than `int` (upstream omits the integer promotion): the frontend's upstream-compatible mode refuses; its default mode translates the promotion.
- The two five-minute libxml2 proofs stay in the default build.
- "Matches upstream" (rule 1) applies to the upstream-compatible mode only [USER 2026-11-28]. The default mode is not bound to upstream: the Caesium model is expected to evolve to be more like C.
- Evaluation order, block-scoped variables and `const` are differences between the model and C. In compat mode they are translated as upstream translates them, with upstream's two extra analyses as warnings in upstream's scope. In the default mode the programs the prepared analyses detect are refused until the model changes [USER 2026-11-28, confirmed]. The aim is reasoning that is faithful to C, which will need a Cerberus-like treatment of these situations in the model (see the Cerberus alignment charter).
- Open before release: the tidied `CLAUDE.md` with the build-coordination rule and the parity sentence; the terms of the frontend files transcribed from OCaml's standard library; the copyright line on AI-generated ports.

Settled by the rules without a separate ruling: fix the negative-enumerator output, the `default`-before-`case` crash (a refusal), the scalar compound literal (a refusal), the mangled name of a header outside the project, the repeated path component; `_Noreturn` is a filed difference; generated modules keep upstream's line numbers while messages show source lines; the Lean files under `RefinedCExamples/linux` follow upstream's folder statement; quality-of-life items in the checker and the messages; the differential table re-filed; a starting point for Lean users.

## The model, the modes and the extensions

[USER 2026-11-28] One design replaces the separate switches. It supersedes decision 5 (the shift behind a configuration setting) and decision 9 (every extension named per source). [Note, 2026-12-10: the points below are kept as they were written. "Perfected" and "gets wrong" are this record's words, not a judgement of upstream RefinedC: A1 adds a side condition that upstream's own source marks as a TODO, B1 adds a behaviour where upstream defines none, and the other cases are places where the Caesium model, upstream's and this port's alike, differs from C. `RefinedC.Compat` holds this port's counterparts of upstream's rules, with no extension. The decision as it stands is in [the charter](../CERBERUS-ALIGNMENT-CHARTER.md#direction-recorded-2026-11-28).]

- **Caesium is upstream's Caesium, perfected.** A change belongs in Caesium if it is an obvious bug fix, something upstream's Caesium is plainly trying to be and gets wrong (the signed-remainder correction, A1), or a behaviour-adding extension, which gives a meaning to something upstream leaves stuck (the arithmetic right shift of a negative operand, B1). On everything upstream deliberately defines, Caesium agrees with it. The test for a proposed change: is upstream's Caesium trying to do this and failing, or deliberately doing something else?
- **Anything else is a new model, stated as one.** A change that alters or removes what upstream deliberately defines (block lifetimes, evaluation order, `const`, `_Noreturn`) does not go into Caesium. Until a Cerberus-like model exists, the default mode gets faithfulness to C by refusing in the frontend what Caesium gets wrong.
- **One Caesium, in both modes.** The build-time shift configuration is removed: a behaviour-adding extension needs no switch.
- **One library, two roots.** `RefinedC.Compat` is the port of upstream alone; `RefinedC` adds the extensions (ground bounds, the list rewrite, pointer comparison, boolean arithmetic, the typing rule for negative shifts).
- **One project switch.** `compat = true` selects upstream's frontend behaviour and the port-only root. The upstream example corpus is a compat project; a compat source may still name an extension it adds. In the default mode the extensions are on.
