# Historical plans and reviews

These are records of earlier decisions, experiments and independent reviews.
A command, count or open issue in a record describes the revision named there.
Records written before 2026-11-24 call the `RefinedC` package `CaesiumConsumer`
and its Lake script `caesium-consumer-lake.sh`; links to those paths are dead.
Records written before 2026-11-25 use four more old package names:
`CaesiumLithiumCarriers` is now `CaesiumLithiumTactics`, `CaesiumLithiumEngine`
is `CaesiumLithiumSearch`, `CaesiumDerivations` is `CaesiumRegressions` and
`AilToCaesium` (executable `ail-to-caesium`) is `RefinedCFrontend`
(`refinedc-frontend`). The scripts named after them were renamed to match.
Later on 2026-11-25 `examples-consumer` became `examples/project`; the feature
suite, the checker tests and the upstream reference output moved under
`tests/`; and most scripts moved into `scripts/gate`, `scripts/reports` and
`scripts/upstream`, some under new names (`check-consumer-input.sh` is
`reports/corpus-drift.sh`, `zone-imports.py` is
`reports/dependency-boundaries.py`, the `*-lake.sh` wrappers are
`lake.sh PACKAGE-DIRECTORY`). `git log --follow` on a current file gives its
old name.
These records say "donor" for upstream RefinedC, and link to
`docs/donor-baseline.md` and `docs/DONOR-REPORTS.md`, now
[upstream-baseline.md](../../upstream-baseline.md) and
[UPSTREAM-REPORTS.md](../../UPSTREAM-REPORTS.md).
They also say "carrier" for the Lean counterpart of a Coq definition or
tactic (declarations `fooCarrier` are now `fooTactic`, `carriers.lean` is
`tactics.lean`, `Caesium/CARRIER-DICTIONARY.md` is
`COUNTERPART-DICTIONARY.md`), "clone" or "clone zone" for this port and its
packages that mirror upstream, and "experimental zone" for the extensions.
Until 2026-11-25 the repository was fourteen Lake packages (`Caesium`,
`CaesiumIris`, `CaesiumLithium`, `CaesiumTyping`, `CaesiumLithiumTactics`,
`CaesiumLithiumSearch`, `CaesiumAdequacy`, `CaesiumRegressions`, `corpus`,
`RefinedCFrontend`, `CaesiumHarness` and others), checked by `scripts/check.sh`
with per-package wrappers and axiom censuses in `scripts/` (deleted since). It is now one
package: those directories are layers of `RefinedC/`, `RefinedCTest/`,
`RefinedCExamples/` and `frontend/`, and the check is `lake check`.
For present use, start with the [documentation guide](../../README.md),
[public alpha punch list](../../PUBLIC-ALPHA.md) or [parity roadmap](../AUTOMATION-ROADMAP.md).

| Stage | Records |
| --- | --- |
| Extraction | [Validation and independent consumer](EXTRACTION-VALIDATION.md), [inherited frontend warnings](UPSTREAM-FINDINGS.md), [independent review and dispositions](REVIEW.md). The [extraction](../EXTRACTION.md) and [handoff](../HANDOFF.md) identify the original repository, pins and validated downstream cutover. |
| Initial assessment and sequencing | [Architecture and migration design](AUTOMATION-DESIGN.md), [upstream assessment](REFINEDC-ASSESSMENT.md), [workstream alternatives](RELEASE-WORKSTREAMS.md), [implementation brief](AUTOMATION-STARTER-WORK.md), [plan review and individual reviews](AUTOMATION-PLAN-REVIEW.md) |
| Corpus and initial proof repairs | [Lean corpus refresh](CORPUS-REFRESH.md), [bitfield](BITFIELD-REPAIR.md) and [pointer](PTRS2-REPAIR.md) repairs, [first workflow fixes](STARTER-BUG-PASS.md), [reasoning-spine landing](LANDING-REASONING-SPINE.md), [small consumer scope](SMALL-CONSUMER-SCOPE.md), [performance investigation](SMALL-CONSUMER-OBSTRUCTIONS.md) and [landing](LANDING-SMALL-CONSUMER.md) |
| Iris and Mathlib integration | [Multiset charter](MULTISET-CHARTER.md), [Iris assessment](IRIS-UPDATE-ASSESSMENT.md) and [landing](LANDING-IRIS-UPDATE.md), [multiset composition review](MULTISET-COMPOSITION-REVIEW.md), [instance-boundary review](INSTANCE-BOUNDARY-REVIEW.md), [multiset landing](LANDING-MULTISET.md) |
| Arithmetic and scheduler sequence | [Arithmetic scope after multiset](PARITY-NEXT.md), [ground-bound proof results](GROUND-BOUNDS.md), [scheduler charter](SCHEDULER-DESIGN.md), [scheduler proof results and regeneration limits](../SCHEDULER-CHARTER.md#checked-scheduler-bodies-and-call-chains) |
| First-project rehearsal | The two runs of the [rehearsal](../REHEARSAL.md) on macOS: [2026-12-03](REHEARSAL-2026-12-03-MACOS.md) and [2026-12-09](REHEARSAL-2026-12-09-MACOS.md) |

Earlier correspondence ledgers sometimes refer to files from before extraction.
The [origin record](../EXTRACTION.md) identifies the repository and commit for
those paths. The separate [libxml2 remediation record](REMEDIATION.md)
describes the archived Coq work and its limits.
