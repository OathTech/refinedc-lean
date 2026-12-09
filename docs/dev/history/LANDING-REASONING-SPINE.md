# Reasoning-spine landing

Reviewed candidate: `529eb36` on `landing/reasoning-spine`, based on `e8f6221`.
Status: independent review, full trust gate, default reports and external-consumer
regressions passed. Landed on local main by fast-forward after owner approval.
Publication remains a separate action requiring explicit approval.

## Scope

The candidate collects the reviewed architecture recommendation, the quicksort
annotation port and reusable permutation lemmas, the shared reflexivity
correction enabling nested bitfields, and the let-unfolding correction enabling
`ptrs2`. Both baseline assessment commits are included and clearly labeled
historical. The interpreter, logical rules, ordered search, semantic defaults,
dependency pins and proof resource limits are retained.

## Independent review and disposition

The combined review asks whether the change follows the clone architecture,
uses maintainable general mechanisms, and advances the release goal. Two
reviewers inspected the full main-to-candidate diff independently, including
direct comparison with the pinned donor and additional proof probes.

- A1: the initial let-congruence certificate was invalid for dependent bodies.
  Baseline/candidate probes reproduced two kernel failures. The correction uses
  Lean's existing nondependent-let classification and preserves the original
  conversion proof otherwise. Both cases are now permanent regressions; the
  corrected differential and complete `ptrs2` pass. Both reviewers accepted the
  correction at `8134eaf`; no findings remain open.
- B1: the future multiset plan duplicated a representation and laws already in
  pinned Iris. The plan now reuses `Iris.Std.ListPerm`, adding only missing
  donor-facing support and correspondence obligations.
- B2: a historical frontier report presented obsolete arithmetic sequencing as
  current and linked to a repurposed anchor. Its status and navigation are corrected.
- A2: narrow pointer/list parity repairs have no dependency on broad registration
  retirement. The plan now allows them first or independently; full import
  isolation still requires the registration migration and its separate approval.

Both reviewers conclude that the corrected candidate preserves RefinedC's
reasoning architecture, uses reusable mechanisms rather than per-example solver
cases, and advances the release without claiming complete parity. Additional
probes cover protected function witnesses, dependent local chains, type-valued
bindings, delayed witnesses, dependent projections and data results. The
corrected probes pass and their named declarations report no axioms.

## Validation

The candidate owns its dependency clones, OCaml switch, frontend build and Lean
artifacts. Source acquisition used explicit local Git transports, an opam
repository snapshot and private copies of downloaded package sources. Its
compiler, frontend dependencies and generated frontend were built locally with
opam sandbox hooks enabled. Lean build caches were privately primed from existing
checkouts. This is an incremental integration check, not a cold or remote setup test.

The full trust gate passed at `8134eafd5e95d1ebdd502a4f9599f85a49a0e0e0`
(tree `88e60cf54be8aea6554bf80ee26260941f4683f3`): all required packages built,
all eight axiom censuses passed, and all six theorem roots and their import
closures passed fresh kernel replay. This includes the frontend, harness,
execution soundness and function adequacy, the accepted corpus and small consumer.
The focused correction builds and reviewer probes also pass. The original complete
`ptrs2` theorem checks at unchanged limits, with a measured kernel time around
59 ms. Reproduce the full gate and default reports with:

```sh
CAPPED_MEM_MAX=16G scripts/check.sh
CAPPED_MEM_MAX=16G scripts/report.sh
```

The reports are nonblocking claim-point checks; their findings are recorded
separately from the trust result. All six default reports passed: dependency
boundaries, registration shapes, carrier failure boundaries, the deliberate
consumer refusal, generated-input drift and example-project outcomes. The six
example sources regenerate without tracked-file drift and match `EXPECTED`:
31 checked proofs and three unchanged refusals (`member`, `test`, `ptr_id_test`).
Their aggregate theorem root builds, passes its axiom census and freshly replays.
Optional donor, differential and automation diagnostic groups were not selected;
no fresh full-corpus donor comparison is claimed. No new gate is introduced.
The gate reproduces the existing 821 warnings in pinned generated Cerberus and
LemLib modules, with none outside those modules. These remain governed by the
existing exception in `CLAUDE.md` and are not suppressed.

An independent external consumer is pinned to the exact corrected commit above,
with verified private dependency paths/revisions, private library build caches
and the candidate's own frontend/CLI. Following
[the tree-model recipe](../../../examples/tree-model/README.md), original, renamed and
source-edited examples each check three theorems with standard axioms and fresh
replay. Both negative controls exit 1 with zero checked theorems at their intended
`Leftmost` obligations. Source editing/regeneration preserves the side proof and
its generated copy byte-for-byte. This is an incremental local-Git consumer
regression, not a new network-fetch or cold-setup claim.

The validation-record follow-up changes documentation only; implementation,
tests, generated sources, build settings and pins remain those of reviewed and
checked commit `8134eaf`. Main received candidate `529eb36` by fast-forward;
the subsequent landing-status update changes documentation only. Reviewer
worktrees and scratch evidence are disposable; reproduction uses the commands above.
