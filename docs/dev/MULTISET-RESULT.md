# Ordered multiset allocator

The generated `paper_example_2_2/free` theorem now builds from its C annotations
through the normal Consumer route. It proves insertion into an ordered free list
with exactly one added occurrence of the new chunk size, including equal-sized
chunks. This closes one upstream theorem; it does not prove a general allocator
or implement Rocq's `multiset_solver` algorithm.

**Landed on local `main` after owner approval of `86e60e5`.** The
[landing record](history/LANDING-MULTISET.md) summarizes the result and validation. The
[composition review](history/MULTISET-COMPOSITION-REVIEW.md) found that importing this
model broke ordinary nested-collection search. The owner-authorized
[instance boundary](INSTANCE-BOUNDARY.md) replaces wrapper exceptions with
explicit rule registration and native matching for ordinary Lean instances.
Its regressions, full trust gate and independent implementation review pass.
The candidate now restores unmodified upstream Iris and supplies a
[project-local interface](MATHLIB-INTEGRATION.md#current-project-local-interface)
for its two colliding list lemmas. That correction also passes the full trust
gate and independent review. Publication requires separate approval.
The boundary document records the current claim-point report status.

[USER] 2026-11-16: approve the measured 400,000-heartbeat production recipe for
this declaration and extend the existing generated-template lint exception to
Mathlib's unused-tactic check. Both remain declaration-scoped; the reasons are
recorded beside the recipe and generated theorem.

## Architecture and correspondence

`RefinedC.Lithium.Multiset` exposes Mathlib's existing finite multiset as
`gmultiset`. The explicit import is the mathematical support boundary; ordinary
Lithium clients do not import this model implicitly. `LeanSupport.MathlibImports`
exports the mathematical API without Lithium registrations. The
[integration report](MATHLIB-INTEGRATION.md) records the earlier wrapper-opacity
adapter and superseded Iris patch; the project-local interface replaces the
dependency patch, and the [instance boundary](INSTANCE-BOUNDARY.md) replaces
the opacity adapter. The boundary
changes candidate admission, matching and cross-boundary ordering while retaining
the search loop, typing rules, counterparts and semantic policies.

The mathematical correspondence is by element multiplicities:

| Upstream operation | Lean annotation | Meaning |
| --- | --- | --- |
| `gmultiset nat` | `gmultiset Nat` | Finite multiplicities of natural sizes |
| Empty multiset | `∅` | Every count is zero |
| `{[+n+]}` | `{n}` | One occurrence of `n` |
| Additive union `⊎` | `+` | Sum the counts |
| Membership | `∈` | Positive count |
| Multiset inclusion | `≤` | Compare counts pointwise |

Mathlib's `∪` instead takes maximum counts and its `⊆` compares membership only;
neither substitutes for the corresponding count-sensitive operation. Inclusion
is documented for authors but is not needed by this allocator. This is reviewed
mathematical correspondence, not a cross-kernel equivalence theorem.

The generated recursive type retains the nonempty/null distinction, decomposition
`s = {n} + tail`, ordered-tail condition `∀ k, k ∈ tail → n ≤ k`, recursive exclusive
ownership, padding and the existing layout coercion. `free` retains ownership
of the list cell and uninitialized block, the minimum-header-size precondition,
and the loop's wand rebuilding the whole list from its current tail. The C body
and control flow are unchanged. The headline statement is
`typed_function impl_free type_of_free`, parameterized only by the existing
`TypeG` context. The included `copy_alloc_id` definition is inlined, not a second
allocator proof.

The source's `rc::tactics` hole is upstream's `all: multiset_solver.` in the port's
fronts, `liAllGoals multiset_solver`, since 2026-11-26 ([USER]): the
`multiset_solver` counterpart of `RefinedC.Lithium.Multiset` is one `simp_all`
pass over Mathlib's multiset lemmas followed by `omega` or `grind`, not stdpp's
algorithm. Until then the hole was a goal-specific alternation over
`Multiset.cons_ne_zero`, `Multiset.cons_swap`, membership simplification and
`grind only`. It closes six residual pure goals after the existing typing automation.
The [diagnostic](ALLOCATOR-DIAGNOSTIC.md) records these obligations, measured
budget and kernel replay. There is no allocator-specific metaprogram or new
solver. These contracts, mathematics and annotation-level reasoning can survive
changes to the engine that executes the typing rules.

## Validation and reproduction

After [ordinary setup](../SETUP.md), run from the repository root:

```bash
scripts/reports/corpus-drift.sh --refresh examples/paper_example_2_2.c
lake build RefinedCExamples.examples.paper_example_2_2.generated_proof_free
lake build RefinedCTest.Mathlib
(cd examples/project && ../../scripts/refinedc-lean check src/ordered_free.c)
scripts/check.sh
scripts/report.sh
scripts/upstream/check-frontend-lean.sh -c paper_example_2_2
```

The normal allocator build passes without warnings. The named Mathlib tests
also pass: the three existing instance-wrapper regressions, duplicate count two,
and inequality of the duplicate multiset with a singleton. The complete theorem
covers null-tail insertion, insertion before an equal/larger head, and traversal
past smaller heads with the rebuilding wand.

`examples/project/src/ordered_free.c` is the same port under a different filename
and `proofs.src.ordered_free` namespace, importing the public library. Its
function-specific budget is in `rc-project.toml`. The public check passes: one
complete theorem, only `propext`, `Classical.choice` and `Quot.sound`, and fresh
kernel replay. It is included in that project's
ordinary outcome report, theorem root, axiom census and fresh replay.

The wrong-count control changes only the postcondition to return `s`, losing
the inserted occurrence. Generation and the specification build succeed, but
the complete proof fails at the false `n ::ₘ s = s` obligation (`grind` failure),
not a resource limit. Removing the explicit support import fails in the
specification with unknown `gmultiset`. Both public commands exit 1.

Reproduce these controls from `examples/project` by copying `src/ordered_free.c`
to two temporary sources. In the first, replace only
`own p : {{n} + s} @ chunks_t` with `own p : {s} @ chunks_t`; in the second, remove
`//@rc::import Multiset from RefinedC.Lithium`. For each, run
`../../scripts/refinedc-lean check --heartbeats "free 400000 production control" src/NAME.c`.
Inspect the reported failure, then remove the temporary source and its generated
`proofs/src/NAME/` directory. No failing proof enters an accepted root.

The focused corpus report passes: both C definitions are kernel-equal to the
reference-map terms; the specification elaborates; the proof reports
`pending-engine` in that intentionally engine-free package. These three measured
outcomes replace the obsolete missing-counterpart expectations. The public Consumer
proof result is separate. The initial runs failed on missing optional upstream and
libxml2 inputs; independently provisioning their pinned local sources resolves
those setup failures. The prerequisite frontend differential also reports all
57 sources identical.

Independent review identified an incomplete consumer cache override: Mathlib
prioritizes `MATHLIB_CACHE_DIR` over `XDG_CACHE_HOME`, so setting only the latter
left a consumer pointing at the tool checkout's cache. The public command now
sets both under the consumer's own `.lake/cache`. This is a one-line correction
to the existing isolation rule.

The first whole build exposed five unused-tactic warnings in a handwritten
spinlock proof when the new tactic linter was imported by the shared code/spec
style bridge. In particular, Iris `irename` changes a goal's type in place while
this linter compares goal identifiers, producing a misleading no-effect warning.
The import now belongs alongside the other two tactic-linter imports in automatic
proof modules only, through the small `RefinedC.Lithium.TemplateLinters`
module-system bridge required by legacy generated files. A direct Mathlib import
produced a module-interface warning and was replaced before validation. Handwritten proofs receive no new suppression, registration
or edits; explicit Mathlib imports retain their own lint behavior. The obsolete
validation runs were stopped to regenerate and validate this corrected scope.

Independent pre-landing review of `2084a7e` found no remaining contract or proof
defect in the inspected changes. It verified both cache and import-boundary fixes
and the corrected roadmap count. The reviewer independently re-elaborated the
allocator and separately named consumer, checked all five Mathlib regressions
and relevant axioms, passed fresh replay of the allocator/test import closure,
and reproduced both negative controls. The final bridge and allocator were
compiled through a private overlay matching the committed sources without
warnings. Review also confirmed that unrelated generated-file changes are only
the documented linter compatibility edits.

The reviewer did not independently rerun frontend regeneration, public CLI
controls, the whole repository gate/report or remote-only setup.

The author completed `scripts/check.sh` at code candidate `2084a7e` (tree
`3ea9e9ad05e73dfe0566c7eda45a23819833fe6a`): **GREEN**, 895 seconds. All required
package builds, enforcing axiom censuses and fresh kernel replays passed. The
allocator headline theorem uses only the standard trio. The 821 distinct pinned
frontend warning lines were replayed three times (2,463 emitted lines), confined
to generated frontend Lean and LemLib; see [UPSTREAM-FINDINGS](history/UPSTREAM-FINDINGS.md).
No new project warning remains. Earlier stopped validation runs are not passes.

The final focused corpus report is **GREEN**. The complete `scripts/report.sh`
invocation is **RED**, solely because the new independently named allocator was
missing from `examples/project/EXPECTED`'s upstream-source directive. Its expected
outcome row was present and matched. The other five reports passed, as did every
example's observed outcome, generated-file drift, theorem-root build, axiom
census and fresh replay. Commit `f77e2eb` corrects that one classification line;
rerunning the existing comparison against the captured observations passes:
33 of 34 upstream-source functions checked, one unchanged expected list-test timeout,
and one separately counted owned alignment proof. No proof or C source changed,
so the expensive proof runs were not repeated for this metadata correction.
Reproduce that focused comparison after a report run with:

```bash
python3 -I examples/project/check-rows.py --compare \
  examples/project/EXPECTED examples/project/.lake/check/observed
```

The reviewer independently verified the one-line classification correction and
reran the same comparison successfully, including uniqueness of all 35 observed
function identities. The raw report's red result is not relabeled green. This
focused recheck resolves that report finding. The former Iris publication
prerequisite is superseded by the project-local correction.

## Landing boundary and next work

The [composition regression](history/MULTISET-COMPOSITION-REVIEW.md) is corrected by
the reviewed [instance boundary](INSTANCE-BOUNDARY.md). The candidate restores
upstream Iris `8293092f` using the independently reviewed project-local interface
described in the [integration report](MATHLIB-INTEGRATION.md). Candidate `afe5765`
passes the complete trust gate. It does not require publishing an
Iris patch. The owner-approved candidate is on local `main`; publication still
requires separate owner signoff.

After this milestone, the roadmap's next capability candidate is the
[scheduler](SCHEDULER-CHARTER.md): explicit model parameters and representative
complete proofs, before expanding to its twenty obligations. That charter still
requires owner approval. This allocator result supplies reusable mathematics and
evidence that the existing reasoning architecture handles the example; it does
not lift the engine/tactic freeze or justify a general automation rewrite.
