# Bitfield composition: shared reflexivity defect

Status: implemented, independently reviewed and landed on local main with candidate
`529eb36`. Later combined validation is in [the landing record](LANDING-REASONING-SPINE.md).
The standing freeze now permits narrow corrections without new machinery;
design, extension and borderline cases still need owner discussion or approval.
Base: `4554d6d`, after the quicksort increment.

## Cause and evidence

At the base, the unchanged `kvm_pte_table` proof stops at the `FIELD_GET` call's
`normalize_bitfield_eq` requirement under a protected existential. Existing
rewrite rules can extract `pte_type` from `pte_repr`; the bounds and range-empty
conditions are available and their isolated proofs succeed.

Nested search deliberately creates dependent output metavariables with kind
`syntheticOpaque` (`CaesiumLithiumEngine/Apply.lean`, `applyHint`). The normalizer
rewrites successfully, then calls `liExactEqRefl`. That primitive used `isDefEq`
without allowing assignment to this kind of metavariable. It could not fill the
normalized result. The defect reproduces without bitfields or the engine:

```lean
import CaesiumLithium.proof_state
open CaesiumLithium

example : ∃ n : Nat, n = 5 := by
  refine ⟨?_, ?_⟩
  case refine_2 => run_tac liExactEqRefl
```

Save as `.tmp/Reflexivity.lean` and run from the repository root:

```sh
scripts/caesium-consumer-lake.sh env lean ../.tmp/Reflexivity.lean
```

At the base this fails on `?refine_1 = 5`. Wrapping the call with
`Lean.Meta.withAssignableSyntheticOpaque` succeeds. A scratch-only bitfield hint
with that change closes the complete unchanged `kvm_pte_table` proof at existing
limits; `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.
The scratch hint added a competing registration and was used only for diagnosis;
it is not shipped. Validation below covers the shared correction itself.

## Change and scope

In `CaesiumLithium/CaesiumLithium/proof_state.lean`, the original unification in
`liExactEqRefl`:

```lean
unless ← isDefEq (← mkEq a a) (← g.getType) do
```

is now:

```lean
unless ← withAssignableSyntheticOpaque (isDefEq (← mkEq a a) (← g.getType)) do
```

This follows `liRefineCore`, `liUnifyCore` and the primitive's declared RefinedC
contract. The engine, rewrite carrier, bitfield rules, hint priorities, extern
adapters and generated scripts are unchanged. The completed theorem is registered
in the normal consumer build and theorem root.

This increment covers this primitive, focused tests in existing modules,
consumer theorem registration and corresponding documentation. No new machinery
or search algorithm is introduced. Landing and publication still need separate
approval.

The implementation brief distinguishes the contracts: cloned reflexivity may
infer an unknown on either side, as RefinedC does. The donor's `NormalizeBitfield` hint has
no known-input mode or guard. For known-input calls, test that the designated
result is inferred without changing unrelated holes. The stricter no-input-guessing
contract remains a requirement for any future separate normalizer. Restricting
every legacy invocation would be an additional behavior change.

## Validation and reproduction

- Passing regressions cover opaque witnesses on both equality sides; false
  equality, failed-attempt rollback, and preservation of unrelated opaque holes.
- Both original bitfield adapters: nested known-input production, incompatible
  fixed output, conditional premises, and continuation/shelf restoration.
- Complete unchanged `kvm_pte_table` and `kvm_pte_valid`, with callee specifications
  explicit. This does not verify the bodies of `BIT` or all other callees.
- Lithium, Engine, Carriers, Consumer, Adequacy, Derivations and the accepted
  `examples-consumer` root build without warnings. The logic, engine/carriers,
  consumer, adequacy, derivations and example censuses permit only `propext`,
  `Classical.choice` and `Quot.sound`. Fresh kernel replay covers the consumer,
  adequacy, derivations and example theorem roots, including accepted quicksort,
  pointer/list and libxml2 proofs.
- At this increment, existing stops remained: untranslated tactics in `member` and `test`, expression
  reification in `ptr_id_test`, and whole-theorem kernel timeout in `ptrs2`.
  The subsequent [pointer repair](PTRS2-REPAIR.md) closes `ptrs2`; the other three
  remain unresolved failures.
- The public tree model's original and renamed modules each check three theorems
  with standard axioms and fresh replay. Both negative controls stop at their
  intended `Leftmost` obligations, with zero checked theorems. This uses an
  independent consumer pinned to implementation commit `9981061`, local Git
  transports and private copies of build artifacts, with the unchanged primary
  checkout's CLI/frontend. It is not a cold or remote-fetch setup test.

The C, annotations, specifications and generated files are byte-identical to
`4554d6d`. Lean limits and dependency pins are unchanged. The full repository
`scripts/check.sh` gate was not rerun: the feature worktree's frontend dependency
is not provisioned. These results cover the affected logic and consumers, not a
new frontend or full-corpus validation.

From a provisioned checkout, the main checks are:

```sh
scripts/caesium-lithium-lake.sh build
scripts/caesium-lithium-engine-lake.sh build
scripts/caesium-consumer-lake.sh build
scripts/caesium-consumer-lake.sh env lean ../scripts/check-consumer-axioms.lean
scripts/caesium-consumer-lake.sh env leanchecker --fresh CaesiumConsumer.Theorems
git diff 4554d6d --exit-code -- AilToCaesium/examples-lean CaesiumConsumer/refinedc_lean
```

The remaining build/census/replay commands are the corresponding package lines
in `scripts/check.sh`. The external consumer and its negative controls follow
[the tree example instructions](../../../examples/tree-model/README.md).

Two independent implementation reviews found no blocking correctness or trust
issue. A stale theorem-count comment was corrected. The separately reproduced
abbreviation lookup bug below is recorded for its own repair; it does not block
this correction. The earlier assignment concern is addressed by distinguishing
generic unification from a future strict normalizer.

## Separate finding: abbreviation lookup

Direct `liTypeclassesEauto` search on `SimplAnd P Q` fails with zero candidates,
while `SimplAndImpl false true true P Q` works. The engine indexes the unreduced
goal head, although its hint and local-hypothesis paths expand these abbreviations.
This pre-existing bug remains for a separate correction; the bitfield regression
uses the expanded form actually produced by the interpreter. It is not a
justified refusal or repaired by the reflexivity change.

For example, with the engine and carriers registered, compare these goals under
the same local `SimplAndImpl false true true P Q` instance:

```lean
import CaesiumConsumer
open CaesiumLithium

example (P Q : Prop) [SimplAndImpl false true true P Q] : SimplAnd P Q := by
  run_tac liTypeclassesEauto

example (P Q : Prop) [SimplAndImpl false true true P Q] :
    SimplAndImpl false true true P Q := by
  run_tac liTypeclassesEauto
```

Run with `scripts/caesium-consumer-lake.sh env lean ../.tmp/Alias.lean` after
saving the snippet there. The first goal fails and the second succeeds.
