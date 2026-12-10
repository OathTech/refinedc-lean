# Lean instances and Lithium rules

[USER] 2026-11-17: implement a clean boundary between ordinary Lean instances
and Lithium's upstream-style matching, subject to preserving a principled design.
This authorizes the boundary correction; other engine work remains frozen.

[AGENT] 2026-11-17: use an explicit, scoped per-instance marker and separate
candidate indexing, preserving the existing search and continuations. Preserve
upstream ordering among explicit rules and Lean ordering among ordinary instances;
at equal mapped cost, the explicit database precedes ordinary globals.
The independent design review required native indexing as well as transparency,
and explicit source migration rather than inferred namespace ownership.

## Author interface

Ordinary `instance` declarations participate through Lean's goal index and
instance transparency. Imported type synonyms such as `Functor.Comp` stay folded
where Lean keeps them folded. No Mathlib-specific opacity registrations are used.

A rule intended for Lithium's database matching opts in at its declaration:

```lean
@[li_instance] instance (priority := 1001 - 0) my_rule : MyClass ... := ...
```

For upstream's existing-instance pattern:

```lean
attribute [instance 1001 - 0, li_instance] my_rule
```

`li_instance` selects matching policy, not availability or priority. The ordinary
Lean instance registration remains authoritative. `attribute [-instance]` cannot
be bypassed by a marker. `attribute [local li_instance] rule`,
`attribute [-li_instance] rule`, and scoped markers use Lean's scope mechanism.
For a scoped rule, use `@[scoped li_instance] scoped instance ...`.

The small registration module is
`RefinedC.Caesium.LeanSupport.LithiumInstances`, in the common dependency of RefinedC.Iris
and RefinedC.Lithium to avoid a logic-package cycle. It contains no logic or search
implementation. The shared namespace is an API name, not an ownership heuristic.

## Search contract

- Marked active globals enter the existing upstream discrimination net and match
  under the hint database's opacity. A failed upstream match does not retry the same
  declaration as an ordinary Lean instance.
- Unmarked active globals are selected from Lean's index against the actual goal,
  with quantified binders opened, reducible class aliases recognized,
  erased/private visibility respected, and native unfolding restored independently
  of the caller's upstream predicate. They retain Lean's effective index order:
  stable ascending priority sort, then reverse.
- Both lists enter the existing cost ordering, premise processing, shelving,
  backtracking and continuation search. At equal cost, local hypotheses and
  explicit database rules/externs precede ordinary globals. Within the former
  group the existing upstream order is unchanged; within the latter Lean's order is
  retained. Upstream provenance checks concern only the former group.
- Marker changes participate in upstream-cache validity, even if Lean's active
  instances have not changed. Ordinary candidates are queried for the current
  goal and scope.
- Upstream registration-order metadata includes only explicit Lithium instance
  events and externs. Its imported cache also tracks marker membership, so
  local changes to imported rules cannot reuse stale ordering metadata.
- Final `liTypeclassesEauto` discharge checks the successful search term with
  ordinary Lean transparency. It does not repeat matching under the caller's
  upstream opacity; ordinary `liExact` elsewhere retains its existing behavior.

This restores native **indexing, transparency and relative candidate order**, not equivalence to
`inferInstance`. Lithium still has its own premise order, hint modes, output
argument handling, shelving and enumeration. It retains depth-first search, not
Lean's tabled cycle handling. The existing cost mapping saturates priorities
above 1001 at cost zero; a marked priority-1001 rule therefore precedes an ordinary
priority-2000 rule at that cost. No replacement engine or extra
solver profile is selected. Imports may deliberately add applicable rules; they
do not silently give ordinary instances upstream unfolding semantics.

## Migration and checks

Ported rule declarations and upstream-shaped test fixtures opt in explicitly.
Generated registrations come from `RefinedCFrontend.LeanPp`; corpus side rules are
edited in their canonical sources and regenerated into consumers. Upstream order
metadata remains independent. The two wrapper exceptions from the original
multiset adapter are removed.

The existing `TCEq` dependency bridge explicitly marks Iris's reflexivity rule:
upstream uses it for equality through folded model definitions. This is an
opt-in for that rule, alongside its existing hint mode, not a policy for every
instance imported from Iris. Native coercions, deciders and collection instances
remain ordinary Lean instances.

The behavioral regressions are
`RefinedC.Search.Tests.InstanceBoundary` and
`RefinedC.MathlibTests`. They cover ordinary and composed wrappers, marked
global unfolding, upstream opacity, an enclosing upstream predicate, scope/erasure,
and equal-sized changes to a warmed marker set. A mixed-class enumeration checks
upstream precedence, native specific-before-generic ordering, and continuation
backtracking across the boundary. Combined controls cover an upstream-opaque alias
under an enclosing upstream predicate and an unrelated late ordinary registration
beside an upstream instance/extern tie. Existing engine tests cover the retained upstream
ordering and continuation behavior. Reproduce with:

```bash
lake build
lake build
scripts/check.sh
scripts/report.sh
```

The corrected Lean implementation (`2d08d7f`, checked on `dbbe28a`, tree
`3a88a5ba19d6794aa0a9d20d78dcebc099465607`) passes the complete `scripts/check.sh`
gate: every required package builds, axiom censuses remain within the standard
trio, and all theorem roots pass fresh kernel replay. That run took 913 seconds;
the existing libxml2 shrink proof accounted for 306 seconds of elaboration.
No proof budget was raised. The immediate follow-ups `f195fd0` and `b824a0e`
correct only reports; the subsequent Iris interface correction is linked below.

The [independent implementation review](history/INSTANCE-BOUNDARY-REVIEW.md) accepted
the corrected boundary. Its three findings are fixed: native events no longer
affect upstream provenance, final tactic discharge respects a successful native
match, and the existing registration speedbump follows the explicit registration
convention. Independent checks include equal-cardinality marker changes on
imported rules, both regression modules' fresh kernel replays, and an axiom
census of all 76 regression declarations. No implementation finding remains.

The full `scripts/report.sh` run returned **RED** because the known
`t03_list/test` timeout now names `transform` rather than `whnf`. The proof remains
STUCK at 200,000 heartbeats. The expected diagnostic is updated without changing
the comparator, status, proof or budget. The focused comparison passes and the
independent reviewer accepted `b824a0e` after reconstructing all 35 observations
from the seven source reports. The original full run remains RED; this is an
expectation correction, not a new theorem or performance improvement. The
focused command, using observations regenerated by the full report, is:

```bash
python3 -I examples/project/check-rows.py --compare \
  examples/project/EXPECTED examples/project/.lake/check/observed
```

The other five reports passed, generated sources match, all 34 accepted example
theorems passed their axiom census and fresh replay, and function counts remain
33/34 upstream-source functions closed plus one separate owned alignment proof.
Optional upstream inventories and differentials were not run.
The inherited frontend dependency warnings remain visible as described in
`AGENTS.md`; this correction adds no suppression.

The [original finding](history/MULTISET-COMPOSITION-REVIEW.md) records the controls that
exposed the defect. The subsequent
[project-local Iris compatibility correction](history/MATHLIB-INTEGRATION.md#current-project-local-interface)
removes the dependency-publication prerequisite. Its complete trust gate and
independent review also pass on `afe5765`, as recorded in the integration report.
No merge is authorized by this report.

The migration checks caught missing opt-ins on generated union tags and the
`TCEq` bridge; these belong in their canonical sources. They also exposed why
native class aliases and ordering matter: `LawfulEqOrd Int` abbreviates a class,
and reordering its native candidates by upstream recency tries mutually recursive
generic order-law instances before the direct `Int` instance. The alias and
ordering corrections restore the accepted `t11_tree_set/empty` and `free_tree`
proofs at their unchanged budgets. No wrapper-name exception or cycle detector
is introduced.

The first full gate on `d6a54d7` failed on the separately owned alignment example:
its priority-1002 extension rule also needed explicit Lithium registration.
That rule is now marked in its canonical side source and regenerated. Default-
priority monotonicity fixtures and the two local mutable-map rules are likewise
explicit. These registrations change no theorem statement or proof body.
