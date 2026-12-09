# Independent automation plan review A

Reviewed original candidate `3ef863eda0afcf70efeb8a4805b423f74f59b8fb` and final
candidate `8089abfa89a8484ad02b6e877be4d4bb2132beed`, against source baseline
`ab78b202b413e18c3aaf5d52bf92429e5dcd4ba7`. Date: 2026-11-13. Intermediate
revisions `8b35d20` and `5af1d00` were also inspected.

**Verdict: accept the final roadmap and starter list as a planning basis.**
The three original findings below are fixed. I found no outstanding blocking
finding in the final pair or the authorized `AGENTS.md` direction addition.
This verdict approves neither implementation nor a freeze change, landing or
publication. The proposed automation gains remain hypotheses to test.

## Scope and evidence

I reviewed both complete planning documents, their revision diffs and the
`AGENTS.md` addition. Source inspection covered the CLI and frontend proof
inventory, search hooks and enumeration, failure combinators, arithmetic
carrier, consumer assembly and setup, recursive-model instances, existing
example outcomes, trust scripts, alignment semantics and widened shift rules.
I also inspected the sibling's historical remediation/interface plans and
reviews, and its `CaesiumExtensions` implementation accounts and policies.
The author's disposition table was not treated as evidence of a fix.

This was a source-only review in a separate worktree: no dependencies were
provisioned or changed, and no Lean, C or donor build, solver benchmark, axiom
census or kernel replay was run. Historical measurements and extraction results
were checked against their recorded scope, not independently reproduced.
`git diff ab78b202 8089abf --check` passed; the candidate changes only four
document files. This review makes no new trust-green or performance claim.

## Original findings and independent disposition

1. **Medium — S3 allowed a mutable path dependency in an isolation test.**
   Original starter lines 119–122 permitted a local path dependency for an
   unpublished branch. That contradicts `docs/SETUP.md:161–168`: the public
   consumer is pinned to an exact Git revision with its own dependency/build
   state, and unpublished candidates already have an explicit local Git
   transport route. A path dependency can make the extension appear to work
   against mutable producer state and does not test the promised workflow.
   **Required correction:** use exact-commit local Git transport, inspect the
   consumer manifest and dependency locations, and require no push.
   **Fixed:** final S3, starter lines 207–215, makes precisely this change.

2. **Medium — S1's existing rows cannot establish source-body coverage.**
   Original starter lines 24–49 described the CLI's rows as per-function and
   proposed aggregate body coverage by exposing them. In fact,
   `scripts/refinedc-lean:377–382` discovers only `generated_proof_*.lean`, while
   `AilToCaesium/AilToCaesium/Main.lean:246–254` deliberately emits no proof file
   for an inlined definition. Wrapping those rows in JSON preserves an omitted
   population. Also, `RcAnnot.lean:590,613` maps explicit skip and absent
   annotations to the same proof kind; `LeanPp.lean:1322` prints their identical
   comment. The CLI cannot reconstruct that distinction reliably.
   **Required correction:** explicitly limit the denominator or add a small
   frontend definition inventory, identify inline bodies as having no
   standalone theorem, test inline/caller and strict-inline-target cases, and
   report the combined skipped/unannotated category unless metadata changes.
   **Fixed:** final S1 adds the inventory, reconciliation, categories and
   controls (starter lines 102–136). The roadmap's current-capability claim
   states the narrower existing denominator. No broad assurance framework is
   needed.

3. **Low — S3 cited a nonexistent instance family.**
   Original starter line 112 described `t08_tree_extra.lean` as containing
   `SimplBoth` and `SimplImpl` instances. Its lines 33–45 contain four
   `SimplBoth` instances, including two symmetric variants, and no `SimplImpl`.
   **Required correction:** name the actual family or cite a different source.
   **Fixed:** final starter line 200 names the four `SimplBoth` instances.

## Assessment of the final roadmap

The architecture analysis is accurate and affects the proposed ordering.
`hooks.lean` exposes first-solution search and continuation-sensitive
enumeration, with process-wide registrations; `Search.lean` and
`proof_state.lean` make assignments, ordering and failure classes observable.
A record refactor alone would not make solvers interchangeable. Arithmetic
already calls Lean `lia` followed by `omega` (`Solvers.lean:49–56`), so the
conditional preprocessing pilot targets a plausible missing capability rather
than an absent native backend. Search replacement and broad reduction
replacement appropriately remain contingent on evidence.

The final direction preserves semantic/rule/interface correspondence while
allowing idiomatic implementations and clearly identified extensions. It does
not mistake kernel acceptance for frontend correctness or complete coverage.
The all-upstream milestone distinguishes source outcomes from theorems,
retains the excluded and Coq-only populations, and explicitly handles manual,
trusted and assumption-bearing cases (`docs/donor-baseline.md:20–47`). Conditional
premises do not become discharged application assumptions, and no project axiom
is authorized to achieve a headline count.

Existing compatibility work is credited accurately. `Caesium/Caesium/lang.lean:360`
contains A1's quotient-range guard; line 376 implements B1's arithmetic right
shift. `examples-consumer/src/alignment_sar_addition.lean` supplies the separate
range, WP and typing support. The sibling extension registry and its policy
labels are real, but its conditional proofs and ASCII leaf correspondence do
not establish original-C correspondence. Its policies cite an older pin;
`3f298d27d` includes frontend traversal adaptation, not a fresh validation of
all old results. The reuse/revalidation proposal respects the current exclusion
in `scripts/zone-imports.py:36` and preserves ratified A1/B1 defaults. The final
wording correctly distinguishes sibling commit ancestry from matching semantic
source blobs in the extracted history.

The `AGENTS.md` addition matches those distinctions, retains existing trust,
worktree and approval rules, and grants no blanket freeze lift. It is standing
direction rather than a progress log or an assertion of a completed mode.

## Assessment of the final starter list

S0 is a useful first-wave exploratory assignment, distinct from S2's diagnosis
of known mechanisms. It exercises real public workflows, permits investigation
beyond its starting examples, has a workflow-based stopping condition and no
defect quota, and distinguishes a tactic failure from evidence of unsoundness.
Its instruction to share evidence avoids a second reporting campaign. Serious
findings can change priorities; unaffected work can continue. It adds no gate.

S1 now has a concrete, bounded coverage contract. S2 supplies a small current
failure frontier without requiring every diagnostic to finish before useful
work. S3 delivers an external verified example and authoring documentation,
tests namespace and constructor variation, and exposes whether public extension
mechanisms suffice. S4 requires an actual arithmetic obstruction, an independent
related obligation, negative controls and separate registration; its expected
benefit is not assumed from historical counts. S5 keeps pointer normalization
separate from `ptrs2` kernel cost. S6 keeps frontend semantic repair separate
from prover improvements and the ASCII extension.

These are feasible implementation briefs with identifiable source boundaries
and useful failure outcomes. Their strongest acceptance feature is distinguishing
a moved stop, a checked obligation, a complete function and a donor-parity claim.
The first delivery should follow the final opening: S0 and S3 alongside the
necessary S1/S2 work, and S4 once its evidence and specific authorization exist.
This provides verified examples and reusable proof support before committing
to a backend or a new semantic-mode architecture.
