# Closed integer bounds at the native arithmetic boundary

Implementation of the owner-approved [parity scope](PARITY-NEXT.md), based on
local main `d308e47`. The branch adds a small preparation step to `liaCarrier`;
it changes no C source, annotation, generated proof, contract or proof budget.

## Architecture and correspondence

[AGENT] 2026-11-17: place the adaptation in
`CaesiumLithiumCarriers.LeanSupport.GroundBounds`, called before the existing
arithmetic preparation and native `lia`/`omega` sequence. This is the point
where a Lean representation must become suitable for native reasoning; no
search-engine change or new extension registry is needed.

The donor and cloned `reduce_closed_Z` select natural multiplication and shifts.
They remain unchanged. This separately named Lean adaptation selects three
semantic heads: `Caesium.Z.pow`, `min_int` and `max_int`. Powers alone do not
cover the folded bound in `BIT`. The pass walks targets and hypothesis types,
instantiates already assigned metavariables and reduces only selected closed
terms using the existing kernel reducer. The existing checked conversions
replace the resulting types while preserving local identities and dependencies.
Negative exponents retain `Z.pow`'s zero result.

The reduction and conversion checks use native Lean unfolding settings in a
local scope. An enclosing donor matching predicate must not silently disable
the preparation. Its settings are restored before the remaining solver steps.
No global transparency or import-order policy changes. Symbolic powers remain
unevaluated, though their closed power subterms can normalize. This interface
can remain at the native arithmetic boundary through a search-engine redesign.

`Tests.GroundBounds` checks signed/unsigned bounds, independent and negative
bases/exponents, binders, dependent hypotheses, symbolic terms, assigned and
unassigned metavariables, ambient opacity restoration and a false goal. The
full-context arithmetic cases in `scripts/probes/automation-frontier.lean`
now close directly; its unrelated list/tree diagnostics remain separate.

## Complete proof results

The unchanged complete `tagged_ptr/tag_of` and `pgtable/BIT` proofs pass.
Four previously measured successes also pass and are promoted separately:
`examples/reverse/test`, `examples/tests/test1`, `examples/tests/test_bits` and
`tutorial/VerifyThis/t04_loops/reverse_2`. The required pair passed first. The
subsequent inspection specified by the scope
also found complete, unchanged `tag`, `FIELD_GET`, `FIELD_PREP` and `GENMASK`
proofs passing without warnings. All ten join both the explicit Lake module list
and `CaesiumConsumer.Theorems`.

[AGENT] 2026-11-17: include these four additional observed closures in the
candidate: they need only accepted-root entries, with no further implementation,
source change or budget increase, and their C families have already regenerated
without drift.

This changes the accepted upstream root from 217 to 227 of the 296 intended
body identities, reconciled against the committed donor oracle.
Six are newly solved by this adaptation; four are acceptance promotions. All
six members of the historical ground-bound failure group now pass. This is not
a new full-corpus sweep or a claim about every arithmetic obligation.

The source reviewer requested a fresh baseline for the additional four: the
older census alone could not attribute their success to this change. Direct
runs against clean main `d308e47` reproduced all four failures, resolving that
finding. Complete proofs on the candidate pass with empty diagnostic logs:

| Function | Fresh baseline stop on `d308e47` | Candidate |
| --- | --- | --- |
| `tag_of` | `refined_solver` matching after reaching a ground-power bound | PASS |
| `BIT` | `i ≤ max_int u64` | PASS |
| `tag` | `refined_solver` matching | PASS |
| `FIELD_GET` | `a ≤ max_int u64` | PASS |
| `FIELD_PREP` | `a ≤ Z.pow 2 64 - 1` | PASS |
| `GENMASK` | `l ≤ Z.pow 2 64 - 1` | PASS |

## Validation and review

Focused tests and complete proof elaboration pass. Regeneration of all five C
sources reproduced every committed module byte-for-byte; the follow-up drift
check passes. Independent source review is clear after correcting two stale
baseline descriptions and supplying the fresh baseline above. The new regression
theorems have only standard axioms (or none), and their import closure passes
fresh kernel replay. All ten accepted headline theorems explicitly report only
`propext`, `Classical.choice` and `Quot.sound`.

The existing full `scripts/check.sh` trust gate passed in 918 seconds on
`d59571b`, tree `b48a2217ef6851c9f5de0444efcf04c86e94a2f3`: all required
package builds, enforcing axiom censuses and fresh kernel replays passed.
This includes the existing libxml2 and small-consumer regression roots.
No project warning or resource-limit change was introduced. The pinned frontend
and LemLib still emit their documented inherited warnings.

The separate default `scripts/report.sh` run passed in 743 seconds: dependency
boundaries, registration shapes, carrier failure boundaries, expected refusal,
generated-input drift and example-project outcomes are green. The small
consumer retains its expected 33/34 donor-source successes and unchanged
200,000-heartbeat list-client timeout, plus the separate alignment theorem.
No expectation was weakened. Optional donor/differential reports and a new
full-corpus sweep were not run.

Independent implementation and final evidence review found no outstanding
issue and recommended landing after owner approval. The later changes to this
record and the roadmap are documentation only; the checked code remains
`d59571b`.

[USER] 2026-11-17: approve landing the reviewed arithmetic candidate on local
main. Publication is not authorized. The landing includes the subsequent fresh
independent review of `8316674`, which found no actionable issue.

The design review also found that the existing engine/carriers axiom census
imported only the engine root, which does not import the carriers. An explicit
carriers import corrects that coverage gap in the existing check. No additional
gate or checking framework is introduced.

Reproduce from the independently provisioned checkout:

```sh
CAPPED_MEM_MAX=8G scripts/caesium-lithium-carriers-lake.sh build
CAPPED_MEM_MAX=8G scripts/caesium-lithium-carriers-lake.sh env leanchecker --fresh \
  CaesiumLithiumCarriers.Tests.GroundBounds
CAPPED_MEM_MAX=8G scripts/caesium-consumer-lake.sh env lean -DautoImplicit=false \
  ../scripts/probes/automation-frontier.lean
CAPPED_MEM_MAX=32G scripts/check.sh
CAPPED_MEM_MAX=16G scripts/report.sh
```

For each before/after case, use an independently provisioned checkout at the
relevant revision and run the unchanged complete proof directly, for example:

```sh
CAPPED_MEM_MAX=8G scripts/caesium-consumer-lake.sh env lean -DautoImplicit=false \
  refinedc_lean/linux/casestudies/pgtable/generated_proof_FIELD_GET.lean
```

Substitute the table's other names under `examples/tagged_ptr` or
`linux/casestudies/pgtable`. Baseline failures are expected failures, not passing
tests. Regenerate the candidate's five source families with
`scripts/check-consumer-input.sh --refresh examples/tagged_ptr.c
linux/casestudies/pgtable.c examples/reverse.c examples/tests.c
tutorial/VerifyThis/t04_loops.c`; rerun without `--refresh` to check drift.

The next proposed parity workstream is the scheduler parameter-flow feasibility
witness, before its side-library port and conditional body proofs. Its scope
still needs owner approval; see the [roadmap](../AUTOMATION-ROADMAP.md) and
[scheduler charter](../SCHEDULER-CHARTER.md).
