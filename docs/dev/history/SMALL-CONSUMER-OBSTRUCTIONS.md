# Small-consumer performance findings

This records the investigation at `715151e`, preserved on the local branch
`investigation/list-client-performance`, which is not intended for landing.
The original full-coverage milestone was incomplete: `ptr_id_test` and `member`
checked, but the complete list client `test` still failed at its original
200,000-heartbeat budget. The owner subsequently parked further performance
work and authorized completion of the other tasks, retaining useful local gains.
Current integration and review results belong in
[the landing report](LANDING-SMALL-CONSUMER.md).

## Narrow corrections implemented

- **Expression producer:** `solve_into_place_ctx` now unfolds `W.to_expr_list`
  and `W.to_expr_fields` together with `W.to_expr`. Lean splits the donor's one
  encoder across these mutually recursive definitions. The provisional decoder
  extension from `0a46f7d` is removed. Focused place-continuation tests in
  `CaesiumDerivations.PlaceContextTests` check mixed call arguments, literal
  arguments, concatenation and aggregate fields against the original expressions
  by kernel-checked equality, and assert that no encoder wrappers remain.
  An unsupported nonliteral argument list must still give its specific refusal.
- **Membership annotation:** both maintained `t03_list.c` sources now use
  `liAllGoals (simp_all <;> omega)`. The complete `member` proof checks. Corpus
  output was regenerated with the worktree's private frontend; generated code
  differences are confined to source-location definitions. At this checkpoint,
  the small example project's regeneration and integration remained pending.
- **Identity notation:** the newly reached client failure was an equation of
  the form `?n @@ int size_t = id (3 @@ int size_t)`. Its producer was
  `type_place_id`, not a missing integer rule. The donor imports ssreflect,
  whose `id` is notation for `fun x => x` (`ssrfun.v:490`); the port used Lean's
  named definition. The rule now uses the same lambda, with an unchanged
  definitionally equal statement. No unification transparency policy changed.

The pointer and identity corrections follow the pinned donor source
`2e89846baeaa7f65cbe17e3ae7297a8ed5b4feca`, `theories/typing/programs.v:332–339`
and `:1527–1534`. The installed donor ssreflect source was inspected; a fresh
Rocq execution or whole-corpus donor comparison was not performed.

## Performance evidence and remaining decision

Initially, about 139,000 heartbeats were spent in block introduction before the
client's program loop. Three unfold calls accounted for about 122,000: the
`LET_ID` call, the `RETURN_MARKER` hook and normalization after local substitution.
Direct instrumentation of the reducer found approximately 1.7 million
head-reduction visits in a large pass. Repeated subterms were traversed afresh;
binder reconstruction accounted for little of that cost.

The retained local optimization wraps the existing recursive `liBetaIota` traversal in
Lean's `MonadCacheT ExprStructEq Expr MetaM`. The reduction rules, traversal
order and flags are unchanged. The cache exists only for one call; structural
keys retain metadata and binder annotations, and fresh local IDs distinguish
open bodies. There is no persistent cache or new solver. Regression tests cover
shared expression trees, distinct metadata, metavariable assignments between
calls and different zeta settings; existing Reduction and Structural tests pass.

This gets the client past block introduction and, after the identity correction,
past its first membership call. **It does not close the complete client.** A
budget-preserving diagnostic stopped after roughly 900 reasoning steps, around
the second membership call after reversal. A separate run measuring the existing
`liRStep` phases before exhaustion reported:

| Phase | Approximate heartbeats |
|---|---:|
| Goal-invariant maintenance (`liEnsureInvariant`) | 67,588 |
| Let introduction | 141 |
| Dispatch and search | 79,777 |
| Final simplification | 34,838 |

These are diagnostic totals with small instrumentation overhead, not a benchmark
contract. Remaining cost is distributed across repeated interpreter operations.
There is no demonstrated additional small correction that closes the client.
Further work would investigate goal/environment maintenance, conversion and
search across those steps. It is not established that an architecture change is
necessary, but the evidence no longer supports treating completion as the one
localized reducer repair originally proposed.

**Follow-up:** review that broader performance effort against the planned
engine migration before implementing it. The candidate retains the narrow
corrections and per-traversal cache, now validated and independently reviewed
as recorded in the landing report. It does not raise limits or include `test`
among accepted theorems.
The investigation branch provides the code and diagnosis at the stopping point;
the discarded probes below are reproduced from the recipe, not archived logs.

Two discarded experiments are not in production: stopping unfold rounds when no
requested constant remains still timed out; registering a broad `id_eq` rewrite
also timed out. The identity problem was instead corrected at its source.

## Reversal result retained from the assessment

Both complete reversal proofs fail without their extra annotation on
`l1.reverse ++ x :: l2 = (x :: l1).reverse ++ l2`. In scratch probes, adding
`hint_rewrite List.reverse_cons : lithium_rewrite` closed both without those
annotations, at unchanged budgets and with only standard axioms. The probes were
isolated from the failed early-exit optimization. The subsequent implementation
uses `CaesiumConsumer.LeanSupport.List`; see the landing report for its validation.
The existing carrier folding policy is unchanged.

## Validation at the investigation checkpoint and reproduction

The private frontend and Lean dependency setup is complete in this worktree.
The complete generated `ptr_id_test`, `member`, `ptr_id`, `ptrs2` and tutorial
`permute` check at their existing limits. Place-context regressions and the
Reduction/Structural suites pass without new warnings. The pinned frontend's
inherited warnings remain visible, as documented in `CLAUDE.md`.

The complete `ptr_id_test` and `member` theorems, and the four named
place-context regression theorems, report only `propext`, `Classical.choice` and
`Quot.sound`. Fresh kernel replay passes for separate modules containing each
complete generated proof and for `CaesiumDerivations.PlaceContextTests`.
These targeted checks do not replace the full candidate trust gate.

At this checkpoint no new function was added to accepted roots or coverage totals. Full
candidate trust gates, reports, the independent external consumer and
pre-landing review had not run. The investigation branch is not a landing candidate.

Reproduce the recorded phase measurements in an independent worktree at
`investigation/list-client-performance` (`715151e`), after the documented
dependency setup. From that worktree root:

```sh
export CAPPED_MEM_MAX=10G
scripts/check-consumer-input.sh --refresh tutorial/t03_list.c examples/pointers.c
scripts/caesium-consumer-lake.sh build +CaesiumConsumer \
  +refinedc_lean.examples.pointers.generated_spec \
  +refinedc_lean.tutorial.t03_list.generated_spec \
  +refinedc_lean.tutorial.t07_arrays.generated_spec
scripts/caesium-derivations-lake.sh build +CaesiumDerivations.PlaceContextTests
scripts/caesium-lithium-carriers-lake.sh build \
  +CaesiumLithiumCarriers.Tests.Reduction +CaesiumLithiumCarriers.Tests.Structural
scripts/caesium-consumer-lake.sh env lean \
  refinedc_lean/examples/pointers/generated_proof_ptr_id_test.lean
scripts/caesium-consumer-lake.sh env lean \
  refinedc_lean/tutorial/t03_list/generated_proof_member.lean
scripts/caesium-consumer-lake.sh env lean \
  refinedc_lean/tutorial/t03_list/generated_proof_test.lean
```

The final command is an expected failure, not a successful check.

To reproduce the targeted trust checks, copy the complete generated pointer and
membership proof files into `.tmp/audit/PtrAudit.lean` and `MemberAudit.lean`.
Append `#print axioms` for, respectively,
`refinedc_lean.examples.pointers.generated_proof_ptr_id_test.type_ptr_id_test`
and `refinedc_lean.tutorial.t03_list.generated_proof_member.type_member`. Compile
and replay each module separately:

```sh
for module in PtrAudit MemberAudit; do
  scripts/caesium-consumer-lake.sh env lean -R ../.tmp/audit \
    -o "../.tmp/audit/$module.olean" "../.tmp/audit/$module.lean" || exit 1
  scripts/caesium-consumer-lake.sh env bash -c \
    'export LEAN_PATH="$PWD/../.tmp/audit:$LEAN_PATH"; leanchecker --fresh "$1"' \
    bash "$module" || exit 1
done
scripts/caesium-derivations-lake.sh env leanchecker --fresh \
  CaesiumDerivations.PlaceContextTests
```

The place-context axiom audit imports that module and prints axioms for
`CaesiumTyping.Tests.PlaceContext.{mixed_call,literal_call,concat,fields}`
(one command per declaration).

To reproduce the phase measurement, copy the complete generated `test` proof
to `.tmp`, add `open Lean Meta Elab Tactic`, and replace only `(liRepeat liRStep)` with this
`run_tac` block, retaining the rest of the proof and its budget:

```lean
run_tac do
  let totals ← IO.mkRef (Array.replicate 4 (0 : Nat))
  let measure (i : Nat) (k : TacticM Unit) : TacticM Unit := do
    let before ← IO.getNumHeartbeats
    try k finally
      let elapsed := (← IO.getNumHeartbeats) - before
      totals.modify fun xs => xs.modify i (· + elapsed)
  try
    liRepeat do
      measure 0 liEnsureInvariant
      measure 1 (liTry liRIntroduceLetInGoal)
      measure 2 (liFirst #[liRPopLocationInfo, liRStmt, liRIntroduceTypedStmt,
        liRExpr, liRJudgement, liStep])
      measure 3 (liAllGoals liSimpl)
  finally
    IO.println s!"PHASES invariant,let,dispatch,simpl={(← totals.get).map (· / 1000)}"
```

Run the copied proof with `scripts/caesium-consumer-lake.sh env lean
../.tmp/<probe>.lean`. Scratch proofs, instrumentation and output dumps are
reconstructible and ephemeral.
