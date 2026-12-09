# Development records and plans

These documents record how the port is developed: plans, charters, review
findings, investigations and the history of earlier landings. They are not
user documentation. A command, count or open issue in one of them describes
the revision it names, which is often not the present one. To use the
verifier, start from the [documentation index](../README.md).

Commit hashes of this repository that these documents cite (for example `2c24a081`) are of the development history before the first public commit, which is not published: they are kept as a record and cannot be looked up in the public repository. Hashes of other projects (RefinedC `2e89846b`, the pinned cerberus-lean `3d07098b`, Lem, Iris, Mathlib) are those projects' own and are public.

| Document | What it holds |
| --- | --- |
| [RELEASE-REMEDIATION.md](RELEASE-REMEDIATION.md) | The release-readiness review findings, the action for each, and the owner's decisions. |
| [REHEARSAL.md](REHEARSAL.md) | The first-project rehearsal: the goals someone new to the project should reach on their own machine from a copy of the release candidate and the public documents, and what to record. |
| [RELEASE-EVIDENCE.md](RELEASE-EVIDENCE.md) | Findings and reproductions behind the [alpha punch list](../PUBLIC-ALPHA.md). |
| [AUTOMATION-ROADMAP.md](AUTOMATION-ROADMAP.md) | The roadmap to parity with upstream RefinedC. |
| [AUTOMATION-WINS-PLAN.md](AUTOMATION-WINS-PLAN.md) | Charter: small corrections and features in the present automation. |
| [ENGINE-REDESIGN-CHARTER.md](ENGINE-REDESIGN-CHARTER.md) | Charter: the redesign of the proof engine. |
| [CERBERUS-ALIGNMENT-CHARTER.md](CERBERUS-ALIGNMENT-CHARTER.md) | Charter: aligning Caesium and the translation with Cerberus. |
| [SCHEDULER-CHARTER.md](SCHEDULER-CHARTER.md) | The scheduler example: its model and proof results. |
| [AUTOMATION-FRONTIER.md](AUTOMATION-FRONTIER.md) | An earlier diagnosis of where the automation stopped. |
| [INSTANCE-BOUNDARY.md](INSTANCE-BOUNDARY.md) | The boundary between Lean instances and Lithium rules. |
| [MATHLIB-INTEGRATION.md](MATHLIB-INTEGRATION.md) | The investigation that brought in the Mathlib dependency. |
| [MULTISET-RESULT.md](MULTISET-RESULT.md) | The ordered-multiset allocator proof and its validation. |
| [ALLOCATOR-DIAGNOSTIC.md](ALLOCATOR-DIAGNOSTIC.md) | The heartbeat-budget experiment on the allocator proof. |
| [UPSTREAM-TRAY.md](UPSTREAM-TRAY.md), [upstream-tray/](upstream-tray/README.md) | Findings about RefinedC, Cerberus, Lean 4 and iris-lean, and the drafts of reports. None has been reported. |
| [UPSTREAM-FACT-CHECK.md](UPSTREAM-FACT-CHECK.md) | The fact-check of 2026-12-09: what the repository says about RefinedC and the other projects it cites, what was corrected and what is open. |
| [FEATURE-SUITE-REVIEW.md](FEATURE-SUITE-REVIEW.md), [FEATURE-SUITE-UPSTREAM-REVIEW.md](FEATURE-SUITE-UPSTREAM-REVIEW.md) | Review findings on the feature suite in `tests/features` and their dispositions. |
| [TACTICS-STATUS-RECORD.md](TACTICS-STATUS-RECORD.md) | The measurements, witnesses and reviews behind the limits listed in `RefinedC/Tactics/STATUS.md`. |
| [EXTRACTION.md](EXTRACTION.md), [HANDOFF.md](HANDOFF.md) | Where the source came from and the original handoff to the downstream repository. |
| [history/](history/README.md) | Earlier plans, landings and reviews. Many of their paths and package names predate the present layout. |

The working practices for contributors and agents are in
[AGENTS.md](../../AGENTS.md) and [CLAUDE.md](../../CLAUDE.md) at the repository
root.
