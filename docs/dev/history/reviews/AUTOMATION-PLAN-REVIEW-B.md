# Independent automation plan review B

Final reviewed candidate: `8089abfa89a8484ad02b6e877be4d4bb2132beed`, both
`docs/dev/AUTOMATION-ROADMAP.md` and `docs/dev/history/AUTOMATION-STARTER-WORK.md`, plus the
`AGENTS.md` direction addition. The complete revised pair and `AGENTS.md` were
read at `8b35d205aa8d8f1f651ab37d1bdd09b0cf6db729`; the disposition-only change
to `5af1d0070697fbc1d8c5450bb2f887c890f266d5` and the subsequent final delta were
reviewed separately. `AGENTS.md` is unchanged by both deltas.
Initial candidate: `3ef863eda0afcf70efeb8a4805b423f74f59b8fb`.
Source baseline: `ab78b202b413e18c3aaf5d52bf92429e5dcd4ba7`.
Review date: 2026-11-13.

## Verdict

**Ready as a planning proposal and authorized standing-direction update.** Both
initial findings below are fixed. I found no new or outstanding issue requiring
another revision. This verdict does not authorize implementation, a broader
unfreeze, landing or publication.

The proposal correctly distinguishes an accepted Lean theorem from source-body
coverage and frontend correctness. It also avoids the principal architectural
trap: treating a broad reduction/search replacement as a prerequisite for useful
proofs. S1 delivers a concrete reporting improvement; S2 and S3 test current
mechanisms and public extensibility; S4 is a conditional experiment at a real
existing seam. None establishes that a future native producer will be economical.
If S4 only closes isolated obligations, retain the document's distinction from
complete function closures when evaluating its practical benefit.

## Initial findings and verified dispositions

1. **Medium, fixed — S3 substituted a mutable path dependency for the consumer
   boundary it is meant to test.** Initial `AUTOMATION-STARTER-WORK.md:119–122` permits a local path
   dependency for an unpublished branch. That conflicts with the exact-revision
   `init` workflow named at line 111 and the supported setup in
   `docs/SETUP.md:161–168`: an independent Git dependency with consumer-owned
   build state, including when transport is local. The implementation already
   accepts a local repository through `REFINEDC_LEAN_GIT_URL` and pins
   `REFINEDC_LEAN_REV` (`scripts/refinedc-lean:510–520`). A path-dependent success
   can depend on later source edits or the provider's mutable build state and
   does not establish that the proposed extension works through the shipped
   consumer workflow. **Remedy:** require local Git transport of a committed
   candidate with an exact revision and independent dependencies/build state.
   This needs neither publication nor a new CLI mode. A deliberately separate
   scratch probe may use a different setup, but cannot satisfy S3 acceptance.
   **Verified correction:** the `5af1d00` starter lines 149–155 require local Git
   transport, the full committed revision, independent build state and manifest
   checks, with no publication needed.

2. **Low, fixed — S3's concrete instance reference named a class absent from that
   file.** Initial `AUTOMATION-STARTER-WORK.md:112–113` directs the implementer to
   `SimplBoth`/`SimplImpl` instances in `t08_tree_extra.lean`. That file has four
   `SimplBoth` instances at lines 33–45 and no `SimplImpl` instance. The broader
   capability claim is valid: for example,
   `AilToCaesium/examples-lean/linux/casestudies/pgtable_lemmas.lean:67` supplies
   `simpl_pte_wf_impl`. **Remedy:** say `SimplBoth` for the tree reference, or name
   the additional file when an implication-only rule is actually needed. The
   starter should not imply both instance kinds are necessary for this pilot.
   **Verified correction:** the `5af1d00` starter lines 141–143 name the four actual
   `SimplBoth` instances.

## Assessment against the clarified direction at `5af1d00`

Line references in this section identify `5af1d00`; the final delta below
preserves these contracts and corrections.

- Final roadmap lines 86–102 distinguish semantic selection from proof-support
  provenance. Its cloned/native contracts preserve rule/interface correspondence
  without requiring matching tactic traces; experiments have separate imports
  and processes. This permits idiomatic implementations without quietly widening
  a clone claim. No backend or unnecessary package refactor is predetermined.
- The complete-example destination now has a pinned population, capability-based
  work and a completion criterion (roadmap lines 264–302). I checked the 57/61
  source distinction, manual/trusted/unannotated populations and additional
  theory groups against `docs/donor-baseline.md`. Conditional premises are
  labelled, their concrete applicability remains open until discharged, and
  deferred examples cannot disappear from the inventory. This is compatible
  with the standard-axiom policy rather than a promise to copy donor axioms.
- Existing alignment is credited accurately (roadmap lines 104–113):
  `Caesium/Caesium/lang.lean:360,376` contains A1/B1 and
  `examples-consumer/src/alignment_sar_addition.lean:38,77` supplies the separate
  widened WP/typing rules. Their current default is preserved; no selectable
  semantic mode or general Cerberus equivalence is claimed.
- The sibling extension reuse account (roadmap lines 115–132) matches inspected
  source at `b7c5a1fe3ae148e4f90c036a72b6045a85fde4bf`: explicit frontend selection,
  default donor behavior, separate output namespaces, ASCII leaf correspondence
  and conditional return-body derivations. The pointer example covers the null
  form, not general owned-pointer correctness. The plan treats old measurements
  as historical, keeps the packages excluded here and requires a migration
  decision. Its future mode still owes semantic and adequacy work.
- S3's verified example and S4's conditional reusable improvement now proceed
  without waiting for every diagnostic (starter lines 12–29), connecting the
  immediate work to the example/tactic-library goal. S1's added inventory handles
  inlining and the actual combined skip representation; source inspection of
  `Main.lean:244–262`, `RcAnnot.lean:587–613` and `LeanPp.lean:1320–1322` confirms
  those distinctions.
- The `AGENTS.md` addition is short standing direction, not a session log. It
  preserves the existing main/publication approval rules, trust policy, freeze
  and A1/B1 defaults. The independently inspected content supports its limited
  groundwork claim. The owner-set prose is a paraphrase.

## Final delta at `8089abf`

**Verdict unchanged; no new findings.** S0 (final starter lines 40–94) supplies
the requested early exploratory pass through the real independent-consumer
workflow, source edits, regeneration, side files and negative/nearby cases.
Its investigator can inspect beyond the suggestions, findings may change the
planned order, and its completion condition prevents an indefinite input survey.
It distinguishes tactic incompleteness from soundness failure, requires reduced
reproducers and reports untested boundaries without treating a clean sample as
assurance. Serious semantic/trust suspicions interrupt affected claims while
unaffected work continues. This is useful discovery work alongside S3, distinct
from S2's known-mechanism diagnosis, and creates no new gate or repair mandate.

The roadmap schedules it accordingly (final lines 202–208). The owner-direction
wording no longer places example development after corpus completion. The
alignment provenance now distinguishes sibling Git ancestry from identical
semantic blobs in the extraction (final lines 105–116). Those corrections
preserve existing A1/B1 behavior and avoid inventing extraction history.

## Evidence and limits

This was a source/document review, with no Lean builds, frontend runs, benchmarks
or donor probes. I read both complete initial and revised artifacts and the
revised `AGENTS.md` through `git show`; the author worktree was not modified.
The later disposition and exploratory-pass commits were checked by diff and
the changed sections read in full. Extraction results
and the planning session's zero-theorem reproduction remain attributed evidence,
not independently repeated measurements in this review.

Material source checks included:

- The CLI's skipped-body rows and final success branch
  (`scripts/refinedc-lean:405–411,456–479`) support the coverage concern. Its axiom
  audit and fresh replay at lines 426–453 support the stated proof boundary.
- `examples-consumer/EXPECTED` and its README distinguish 27 donor-route results
  including the manual spinlock proof, two additions and four stops; the separate
  alignment example accounts for the thirtieth accepted module.
- `hooks.lean`, `carriers.lean`, both registration modules and the failure
  combinators confirm the mutable registration and control-flow constraints.
  `Solvers.lean:49–56` already runs native `lia` then `omega`; `base.lean:68`
  defines the integer-exponent power operation S4 proposes to normalize.
- `Reduction.lean`, `NaiveSolver.lean`, the package STATUS files, the tree side
  file and the libxml2 stop records support the proposed separation of reduction,
  solver and extension risks. Historical first stops are not evidence of a
  count of recoverable complete theorems.
- `AilToCaesium/NORMALISATION.md:81–109` records the character implementation
  mismatch and witnesses; the existing trust gate does not prove frontend
  correspondence. Keeping S6 separately scoped is appropriate.
- The parent repository's remediation, native-first prototype, interface-design
  and interface-review documents were inspected as historical inputs. The later
  carrier-specialization review's End/IsEmpty examples independently reinforce
  the need to inspect a full continuation before interpreting a refused arm as
  the capability that will close a function.

The new arithmetic and external-extension mechanisms remain untested. Acceptance
of this plan is not evidence of their success or a recommendation to replace the
search engine now.
