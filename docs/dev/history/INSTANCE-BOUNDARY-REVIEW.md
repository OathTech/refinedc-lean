# Instance-boundary implementation review

This review records the earlier candidate and its dependency pin. The later
[project-local interface](../MATHLIB-INTEGRATION.md#current-project-local-interface)
restores unmodified upstream Iris, superseding the publication prerequisite
mentioned below. Its validation and review are recorded separately there.

Reviewed candidate `d6a54d703dce69d48b3cd57dd0475ad102e09b1b`, parent
`482823a`, against the project direction and the composition failure recorded in
`MULTISET-COMPOSITION-REVIEW.md`. The independent worktree applied the candidate
as `80a1570`; dependency sources and the author's worktree were not modified.

The correction review below covers `2d08d7f` and report-only `f195fd0`,
independently applied as `530b526` and `50c749d`. All three findings are fixed;
their original reproductions and severity assessments are retained below so
the dispositions are checkable.

[AGENT] 2026-11-17: accept the corrected boundary within its documented native
indexing/transparency and retained Lithium-search contract. No implementation
finding remains from this review. Landing still requires a successful complete
trust gate, dependency availability and owner approval; this review provides
none of those approvals.

[AGENT] 2026-11-17: the explicit registration design is a suitable correction,
but the claimed separation of donor provenance checks needs the P2 disposition
below before recommending the boundary as complete. No proof-soundness defect
was found. The separate dependency-publication prerequisite remains.

## P2: native registration events still affect donor provenance checks

`CaesiumLithiumEngine/Hint.lean`, `registrationOrder` and
`importedRegistrationOrder`, pass **all** Lean instance-registration events to
`mergeModule`. Although `checkTieKeys` now filters ordinary candidates out, its
`reg.unsupported` input still depends on those events. An unrelated ordinary
instance registered after its declaration can therefore make an otherwise
working explicit instance/extern pair refuse.

Save this as `.tmp/native-registration-order.lean`:

```lean
import CaesiumLithiumEngine.Register
open Lean Meta Elab Tactic CaesiumLithium CaesiumLithiumEngine

li_engine_registrations_at_declaration

class Unrelated where
  value : Nat
@[instance_reducible] def delayed : Unrelated := ⟨0⟩

class Pick where
  value : Nat
@[li_instance] instance (priority := 1001) donor : Pick := ⟨1⟩
@[li_hint_extern 0 (Pick) : typeclass_instances, li_extern_single_success]
def external : TacticM Unit := do
  evalTactic (← `(tactic| exact (⟨2⟩ : Pick)))

example : Pick := by run_tac liTypeclassesEauto
attribute [instance] delayed
example : Pick := by run_tac liTypeclassesEauto
```

Run `scripts/caesium-lithium-engine-lake.sh env lean -DautoImplicit=false
../.tmp/native-registration-order.lean`. The first proof passes; the second
fails with the F3 refusal that the instance and extern's registration order is
unsupported. Neither the applicable rules nor their declaration/registration
order changed. The ordinary registration has a different class and is not a
candidate for `Pick`.

The existing command's comment still promises that *every* registration is at
its declaration, so this is not a claim that the old engine violates its old
discipline. It is an incomplete boundary: `INSTANCE-BOUNDARY.md` now says donor
provenance checks concern only the explicit group, while the implementation
and the declaration discipline still constrain unrelated ordinary instances.
Either complete that separation, including cache validity when markers change,
or explicitly disposition the retained coupling and narrow the claimed contract.
No additional solver or library-specific exception is needed to state this issue.

## P3: enclosing donor opacity is restored before final tactic discharge

The new native matching scope protects search, but not every caller's use of its
result. Combining the new tests' opaque reducible alias and enclosing donor
predicate gives a remaining limit:

```lean
import CaesiumLithiumEngine.Register
open Lean Meta Elab Tactic CaesiumLithium

class At (n : Nat) where
  value : Unit
instance nativeZero : At 0 := ⟨()⟩
abbrev aliasZero : Nat := 0
hint_opaque aliasZero : typeclass_instances

example : At aliasZero := by run_tac liTypeclassesEauto
example : At aliasZero := by
  run_tac
    let db ← getLiHintDb (m := TacticM) `typeclass_instances
    withCanUnfoldPred (fun _ ci => db.canUnfold ci) liTypeclassesEauto
```

Save as `.tmp/native-opaque-final.lean` and run the same command with that
filename. The first proof passes; the second fails in `liExact`, which cannot
unify `At 0` with `At aliasZero` under the caller's restored predicate. The
native candidate was selected and matched successfully. This is a limitation
of the full tactic composition, not a failure of `searchFirst`'s new indexing
or matching scope. No production proof affected by this combination was found;
this finding is nonblocking if the documented enclosing-predicate guarantee
is explicitly confined to search. Do not imply that the two separate committed
controls establish their composition.

## Architecture and independent validation

The correction removes the growing wrapper-opacity adapter, adds a small
declaration-level marker in a common dependency, and retains the search loop and
continuation mechanism. Ordinary candidates are queried at the actual goal,
with native unfolding restored, before entering the existing search. The native
priority ordering matches the pinned Lean implementation. This is substantially
more maintainable than recognizing foreign namespaces or wrapper names. The
large migration is mostly explicit source annotations, including the printer
and canonical side files; it is not a family of new solvers.

The reviewer independently passed:

- `scripts/caesium-lithium-engine-lake.sh build` (all 1,071 jobs), including the
  existing donor order, replay, registration-shape and boundary regressions.
- `scripts/caesium-consumer-lake.sh build CaesiumConsumer.MathlibTests`
  (all 1,669 jobs), including the nested collections and composed Mathlib wrappers.
- Additional scratch controls for deeper nested wrappers, a quantified native
  instance goal, unequal native priorities above the donor cost ceiling,
  scoped marker erasure, and reactivation in a later scope.
- `#print axioms` for all eight Mathlib instance witnesses (no axioms) and both
  multiset count theorems (only `propext`, `Classical.choice`, `Quot.sound`).
- `scripts/caesium-lithium-engine-lake.sh env leanchecker --fresh
  CaesiumLithiumEngine.Tests.InstanceBoundary`.
- `scripts/caesium-consumer-lake.sh env leanchecker --fresh
  CaesiumConsumer.MathlibTests`.
- `python3 -I scripts/setup-lean-deps.py --check` and
  `git diff --check 482823a 80a1570`.

All Lean work used the checkout environment and 8 GiB caps; no heartbeat or
recursion limits were raised. Scratch sources and replay output are ephemeral.
The review does not repeat the author's complete `scripts/check.sh` gate,
allocator/public CLI controls, frontend regeneration or corpus reports. The
review worktree's `setup-lean-deps.py --frontend --check` failed because its
optional LemLib checkout is absent; that is a validation limitation, not a
candidate source failure. Offline Lean pin validation does not establish remote
availability: Iris `8fc6ee33` remains recorded as unpublished at the manifests'
community remote. No remote check, publication, merge or dependency change was
performed.

## Correction review: `2d08d7f` and `f195fd0`

**Original P2 fixed.** Both current-module and imported ordering metadata now
filter ordinary instance events before constructing the donor sequence. The
original late-registration reproduction passes unchanged. An additional
import-based control warms `registrationOrder`, locally marks the imported
`InstanceBoundary.zeroRule`, replaces that marker with
`InstanceBoundary.NativeRegistration.delayed` at the same marker-set size, and
checks the resulting sequence membership and unsupported-order flag. Only the
explicit late marker produces the expected F3 refusal on `Mixed`; leaving the
scope restores the successful search. `Std.TreeSet.beq` compares marker contents,
and the changed imported-cache key handles these scope changes. This is an
update to the existing cache, not a new search mechanism.

**Original P3 fixed.** The original enclosing-opacity reproduction passes
unchanged. The correction resets ordinary Lean transparency only for final
`liTypeclassesEauto` discharge after search has admitted the witness. It does
not change `liExact` generally or give a failed marked rule a native retry.
The existing marked-rule opacity and donor replay controls still pass.

The reviewer also inspected the additional explicit registrations in the owned
alignment extension, two local mutable-map rules, and monotonicity fixtures.
Their statements and proof bodies are unchanged. The reported initial whole
gate failure on the missing alignment registration is a failure of `d6a54d7`;
the corrected whole-gate result must be reported separately by its runner.

The corrected engine build and targeted Mathlib build pass again. The original
two scratch reproductions and the imported-cache control pass at unchanged
resource settings. A by-defining-module axiom census checks all 66 definitions,
theorems and opaque declarations in `Tests.InstanceBoundary` and all 10 in
`CaesiumConsumer.MathlibTests`; neither module declares an axiom, and their used
axioms are confined to the standard trio.

Both fresh replay commands listed above pass again after the correction,
including the new combined controls. These replays cover the two regression
modules themselves as well as their import closures. All corrected validation
used 8 GiB caps and unchanged Lean resource settings. The by-module census can be
reproduced by importing these two modules and applying the existing
`scripts/check-engine-axioms.lean` census pattern to their two exact defining
module names; the eight named witness `#print axioms` checks above remain the
small direct controls. The original review's frontend and whole-gate limits
still apply.

**Additional P3, report drift, fixed by `f195fd0`.** The first correction left
`scripts/check-w7-registration-shapes.py` treating every `attribute [instance]`
event as a donor registration. Calling its `audit_source` on the original
late-native reproduction falsely reported `delayed` as an unsupported late
registration across kinds. The script now states and checks its conventional
combined instance/marker source shape. The reviewer passed its self-tests and
clone report (344 combined commands, 15 resolve registrations, zero rejected),
and an independent paired control: the original native registration is accepted;
adding `li_instance` to that same late event restores the report. Its stated
scope excludes separate marker commands; this remains a cheap speedbump, not
an exhaustive enforcement mechanism.

The optional private-instance investigation did not establish a new finding:
a `module` file cannot import the legacy `CaesiumLithiumEngine.Register`, so
Lean rejects that setup before any instance search. This review makes no new
claim about marked private instances in a future module-system migration.

## Final report diagnostic: `b824a0e`

The independent follow-up accepted this one-line expectation update. The full
report returned RED because `t03_list/test` exhausted its unchanged 200,000
heartbeats in `transform` rather than `whnf`; the STUCK classification remains.
The reviewer reconstructed the saved observations from all seven source report
pairs and passed the unchanged comparator against the corrected expectation:
35 functions, 33 donor-source proofs closed, one donor-source proof not closed,
and one separately owned proof closed. The original full report remains RED;
the focused comparison resolves its sole changed-diagnostic finding.

The other five reports, generated-input comparisons, example theorem census and
fresh replay passed in that run. The reviewer also checked that the complete
trust gate's GREEN tree is `dbbe28a` and no Lean source changed afterward.
No new finding, proof claim or performance improvement follows from the
diagnostic update. No additional proof/build rerun was needed for that data-only
change; the reproduction command is in `INSTANCE-BOUNDARY.md`.
