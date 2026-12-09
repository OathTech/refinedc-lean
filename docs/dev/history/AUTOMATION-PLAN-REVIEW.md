# Automation plan review dispositions

Initial candidate reviewed: `3ef863e`; final review is recorded below.
The roadmap and starter queue are accepted for planning. These are concise dispositions
of independent findings, not acceptance of an implementation.

| Finding | Disposition and checkable reason |
| --- | --- |
| A-F1: external consumer path dependency breaks isolation | **Fixed.** S3 now uses explicit local Git transport plus the full committed `REFINEDC_LEAN_REV`, checks manifest/dependency locations, and forbids sibling path dependencies, matching `docs/SETUP.md`. |
| B-F1: external consumer path dependency breaks isolation | **Fixed.** Same S3 correction; unpublished candidate validation requires neither a push nor shared build state. |
| A-F2: generated proof rows omit inlined source definitions | **Fixed.** S1 proposes a small inventory in `AilToCaesium/AilToCaesium/Main.lean` from the function traversal and reconciles it with emitted proof results. Inlined definitions get an explicit no-standalone-theorem category; inline/caller and strict-inline-target cases enter acceptance. The roadmap names the narrower existing denominator. |
| A-F2 follow-up: explicit skip and absent annotations share one representation | **Fixed.** S1 reports `skipped-or-unannotated`, matching `RcAnnot.lean` and `LeanPp.lean`, and adds an explicit-skip acceptance case. It does not promise to recover distinctions the frontend discarded. |
| A-F3: tree side-file instance description | **Fixed.** S3 names the four `SimplBoth` instances actually present in `t08_tree_extra.lean`; it no longer attributes `SimplImpl` to that file. |
| B-F2: tree side-file instance description | **Fixed.** Same source-reference correction; no implementation change. |
| A coverage clarification: assumptions/manual/trusted bodies in the all-upstream goal | **Fixed.** Roadmap stage 4 separates supported sources from verified theorems, names scheduler/page-allocator/tutorial assumptions, and requires proofs or explicit conditional premises under the unchanged standard-axiom policy. A donor build or omitted theorem never counts as a verified body. |
| B coverage clarification: pinned population and excluded entries | **Fixed.** Stage 4 restates the historical 57/61 source distinction, four exclusions, 296 theorem files with five manual proofs, 15 trusted and 37 reported unannotated modules, and two Coq-only theory groups from `docs/donor-baseline.md`. It requires reconciliation at the chosen pin, visible reasons/next requirements, and a supported/build-population milestone without hiding excluded sources. |
| Root wording: example development need not await full corpus completion | **Fixed.** The owner-direction wording makes these parallel goals, consistent with S3's first-wave example. |
| Root wording: A1/B1 ancestry versus imported history | **Fixed.** The roadmap attributes implementation-commit ancestry to sibling revision `b7c5a1fe`; it attributes preservation in the extracted repo to identical semantic source blobs, not ancestry to the imported extraction commit. |

The owner-set direction is recorded once in the roadmap and expressed as
standing guidance in `AGENTS.md`, as authorized. The revised plan separates
semantic modes from cloned/native proof support, supplies a path and evidence
standard for all upstream examples, and retains a bounded first batch.

Independent [review A](reviews/AUTOMATION-PLAN-REVIEW-A.md) and
[review B](reviews/AUTOMATION-PLAN-REVIEW-B.md) accepted final candidate
`8089abfa89a8484ad02b6e877be4d4bb2132beed`, including S0, with no outstanding
findings. The earlier findings are resolved individually above and in the
reports. Their reports are preserved unchanged. This was source
and document review: no new builds, runtime probes or solver benchmarks were
performed to validate the proposed implementation. The review verdicts themselves
do not authorize implementation, freeze changes, landing or publication.
