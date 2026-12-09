# Multiset and instance-boundary landing

[USER] 2026-11-17: land the reviewed candidate `86e60e5` on local `main`, then
review the next upstream-parity target. Publication and implementation of the
next target remain separate decisions.

Local `main` fast-forwarded from `ad78247` to `86e60e5`. The landing adds
Mathlib finite multisets, the complete generated ordered-allocator proof,
explicit Lithium-rule registration with native matching for ordinary Lean
instances, and a project-local interface for the two colliding Iris/Mathlib
list lemmas. Iris remains unmodified at upstream `8293092f`.

The final code candidate `afe5765` passed the complete `scripts/check.sh` gate
in 949 seconds: required builds, enforcing axiom audits and fresh kernel replay.
`86e60e5` adds only the validation record. The instance-boundary and local Iris
interface reviews have no outstanding findings. Their scope and evidence are
in [INSTANCE-BOUNDARY](../INSTANCE-BOUNDARY.md) and
[MATHLIB-INTEGRATION](../MATHLIB-INTEGRATION.md#validation-and-independent-review).

The earlier non-blocking corpus report returned RED on a changed timeout
diagnostic. Its expectation-only correction passed the focused comparison and
independent review; the full report was not repeated. Inherited frontend and
LemLib warnings remain visible. Landing adds no new proof budget or suppression.

An identity comparison of the accepted Consumer proof imports against the 296
theorem-bearing oracle files now finds **217 accepted upstream body roots**.
The four additional successes recorded by the earlier corpus refresh remain
outside those roots. This is an accepted-root count, not a fresh full-corpus
success census: the refresh's failure classifications predate the
instance-boundary correction. Scheduler still has twenty intended donor body
theorems and no active Lean counterparts.

The approved feature checkout supplied independent local dependency clones and
disposable build artifacts for `main`; no shared cache or global configuration
was changed. Both Mathlib import-order regression modules build on the primary
checkout. Nothing was pushed. Reproduce the trust checks with the standard
setup followed by `scripts/check.sh`; source and outcome reports remain separate
under `scripts/report.sh`.
