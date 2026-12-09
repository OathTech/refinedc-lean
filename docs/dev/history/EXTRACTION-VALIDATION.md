# Validation of the original extraction

These checks identify the extraction revisions and the authenticated private
handoff in November 2026. Follow the [setup guide](../../SETUP.md) for a current
checkout and the [release punch list](../../PUBLIC-ALPHA.md) for release validation.

## Local validation, 2026-11-13

| Check | Result and reproduction |
|---|---|
| Pinned frontend setup | Passed source generation, native build, pin/stamp checks and 57 handwritten seams. Run `scripts/setup-cerberus-dep.sh --build` then `--check` after SETUP.md provisioning. |
| Required Lean builds, axiom censuses and six fresh replay roots | `scripts/check.sh` passed, exit 0, 557 seconds, at `9b8ab2408374bc2cb9a6866c1f44fab797fe0509` (tree `c4aa3bd71b2d37cd415734301a8c13439eaceac5`). All selected project axioms stay within the standard trio. Later changes restore one C include and documentation; no Lean source or trust-check implementation changed. |
| Extracted package warnings | Zero warnings across the eleven top-level Lean packages and the example package. External frontend warnings remain separately recorded below. |
| Generated consumer inputs | All 504 comparisons pass with `scripts/check-consumer-input.sh` after restoring the omitted included list fixture. Generated proof files remain unchanged. |
| Example outcomes | `examples-consumer/check.sh` passed: six entry sources, 30 checked proofs and four expected stops, unchanged generated files, standard-trio census and fresh root replay. |
| Default reports | The original `scripts/report.sh` run exited RED after the missing include caused the generated-input component to fail. Every other component passed, including examples. The repaired generated-input component was rerun in full and passed; the aggregate command was not repeated. This is a repaired report failure, not an original all-green report run. |
| Independent local Git consumer | Exact Git package `a6e47b14b59e06ab230dfe17d8d152695d955068`, independent dependency clones, offline resolution, 437-job cold build of the actual generated add1 proof, standard-trio axioms and fresh replay passed. No source or build dependency escaped that consumer. |
| Fresh annotated C through the CLI | The same consumer checked a newly written increment function using CLI revision `d54a09d2b5bc64463f4c3893c9179c1be60c1542`: translation, theorem build, axiom audit and the CLI's temporary-root fresh replay all passed. The reproducer is SETUP.md's minimal consumer check. |
| Independent review | The initial six findings and the two integrated-test findings are fixed and reviewed; see the [extraction review](REVIEW.md) for the dispositions and limits. |

The tested Git consumer used unpublished local transport. It does not establish
private authentication or remote acquisition; those are explicit handoff tests.
The user-facing CLI, package layout and theorem sources exercised by that smoke
remain unchanged except the separately tested derivation fixture repair.

## Independent sibling handoff, 2026-11-13

The fresh sibling checkout started at published baseline
`44881224b37c20296126f2857d4d7d798708b993`. Its remote remediation ref matches
`acc0f3c439303fb4eea11e635b2347cdc8226f97`; that material remains separate.
GitHub reports `OathTech/refinedc-lean` as private. A newly initialized consumer
fetched the baseline from `git@github.com:OathTech/refinedc-lean.git`, exercising
authentication and actual remote acquisition. Its manifest records that URL,
exact commit and `CaesiumConsumer` subdirectory. All dependency paths resolve
inside the consumer, with no shared Git object stores.

The sibling owns fresh dependency clones, an OCaml 5.4.0 switch, an opam root,
compiler caches and build outputs. The documented offline acquisition copied
only pinned Git sources for the four Lean dependencies; Cerberus was fetched
from its upstream. No compiled artifacts or switch state came from the parent.
Frontend setup and its 57 seam checks passed. The extracted packages and test
packages emitted zero warnings. The pinned dependencies reproduced 817 Cerberus
Lean warnings and four LemLib warnings; native parser warnings remain visible.

`scripts/check.sh` passed all required builds, enforcing axiom censuses and six
fresh replay roots: exit 0, 634 seconds. The Lean sources and dependency pins
remain those of the published baseline; local changes concern setup, worktree
support and documentation.

[AGENT 2026-11-13] Select an optional checkout-local opam 2.5.2+ to resolve the
system 2.1.5 security-upgrade warning without changing shared machine tooling.

The official 2.5.2 binary at `deps/opam-bin/opam` passed checksum verification.
The local root was migrated and its build, install and removal sandbox hooks
remain enabled. SETUP.md documents the tool requirement and local installation.

The remote consumer's assembly passed a 433-job cold build. SETUP.md's fresh
`increment.c` passed translation, theorem compilation, standard-trio axiom audit
and fresh kernel replay through `scripts/refinedc-lean check`. The deliberate
`refusal.c` exited 1 with the expected type-system stop, zero checked theorems,
one stuck function and no proof `.olean`. These are remote-consumer results for
the published baseline, not remeasurements of the historical donor tables.
Reproduce both cases with SETUP.md's minimal consumer check and refusal example.

[USER 2026-11-13] Use separate worktrees for new features; the repository owner
must explicitly approve landing on `main`. This setup may stay in its checkout.

[AGENT 2026-11-13] Adapt sibling worktree helpers with private dependency clones
and logic caches; shared switches and Git redirects conflict with checkout isolation.

A disposable worktree passed an incremental typing build; dependency/object-store
and build-file isolation checks passed, as did existing-destination and mainline
branch refusals. Invoking the helper from that worktree correctly created another
worktree under the primary checkout. Reproduce with
`scripts/new-worktree.sh <branch>` and the typing build documented in SETUP.md;
C frontend provisioning remains worktree-local. AGENTS.md records the workflow.

The first aggregate report attempt failed because package discovery descended
into the new disposable worktree. That run was stopped after the failure was
identified. The report now excludes the primary checkout's `worktrees/` storage;
testing with a real worktree passes, while an unclassified package in this
checkout still reports RED. All ten existing boundary self-tests also pass.

The complete corrected `scripts/report.sh` run passed, exit 0, 690 seconds:
all 504 generated-input comparisons matched and all six example sources matched
their expected outcomes. The five donor sources contain 33 functions: 27 checked
as donor, two with additions and four not closed. The project-owned source adds
one separately classified checked function, with an addition. The generated files
were unchanged, all per-source fresh replays passed, and the aggregate example
root passed its standard-trio census and fresh replay. Optional donor inventories,
differentials and frozen automation diagnostics were not selected.

## Open and parked work

- Fix upstream frontend warnings, then review a repin: 817 generated Cerberus Lean
  warnings, four LemLib warnings, and native parser conflicts. None is suppressed
  by extraction; see UPSTREAM-FINDINGS.md. This is not a warning-free dependency
  build.
- Optional donor/Coq comparisons and full frontend/driver differentials were not
  rerun. Their explicit inputs and reconstruction limitations are in
  DONOR-REPORTS.md. The broader 206/296 plus five-addition and libxml2 18/2/5
  comparison figures remain historical; building imported theorem roots does not
  remeasure the donor's outcome table.
- Keep the four expected example stops explicit. Search-engine/carrier fidelity
  work remains frozen at its existing scope; extraction adds no solver primitive
  or resource-budget increase.
- The reviewed archive of the earlier Coq verification of libxml2, with its
  code and recipes, was preserved apart from this repository and is not part of it.
  No Coq proof was rebuilt. UIP assumptions, patched bodies, incomplete contracts,
  timed nonresults and inherited whitespace findings remain open; see
  REMEDIATION.md. It is excluded from the default gate.
- At extraction, the downstream dependency cutover was a separate task. It
  subsequently landed. See the [downstream handoff](../HANDOFF.md).
  This handoff did not modify the parent, merge the remediation branch or publish
  any additional commits.

Scratch reports, traces and the independent smoke checkout are ephemeral. Their
conclusions and reproduction commands are retained here; the build state can be
regenerated through SETUP.md.
