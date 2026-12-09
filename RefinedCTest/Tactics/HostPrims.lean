import RefinedC.Tactics
import RefinedCTest.Lithium.proof_state_tests

/-!
# The counterparts-side translations of the host's primitives: for each translation, its class-1 shape
(under `first`, the alternative taken) and its class-3 shape (raised, not caught by `liTry`). Tests, never proofs: a
failing `example` fails the build.
-/

namespace RefinedC.Tactics.Tests
open Lean Elab Meta Tactic RefinedC.Lithium RefinedC.Lithium.Tests

/-! ## `localHint`: `trivial`'s cost-0 local hint — the conclusion's `isDefEq` pre-check is the
ordinary failure (class 1), the host's `apply` after it has none. The probe pair: Coq's `solve [trivial]` closes `P 3`
from `h : forall n, P n` and fails on `Q 3`; here the same, the failure the pre-check's. -/
example (P Q : Nat → Prop) (h : ∀ n, P n) (hq : Q 3) : P 3 ∧ Q 3 := by
  run_tac do
    let saved ← getGoals
    let hExpr := (← getLocalDeclFromUserName `h).toExpr
    let pI := mkIdent `P; let qI := mkIdent `Q
    -- the hint applies: the pre-check passes, `apply` closes
    let g1 ← mkFreshExprSyntheticOpaqueMVar (← Tactic.elabTerm (← `($pI 3)) none)
    setGoals [g1.mvarId!]; liSimpleApplyComplete .localHint `h hExpr
    unless (← getUnsolvedGoals).isEmpty do throwError "the local hint should close `P 3`"
    -- the hint does not apply: class 1 at the pre-check, under `first` the alternative is taken
    let g2 ← mkFreshExprSyntheticOpaqueMVar (← Tactic.elabTerm (← `($qI 3)) none)
    setGoals [g2.mvarId!]
    raises "the pre-check" (fun e => liIsNoMatch e && (liMessageText e.toMessageData).startsWith "trivial: the hint `h`'s conclusion") (liSimpleApplyComplete .localHint `h hExpr)
    liFirst #[liSimpleApplyComplete .localHint `h hExpr, pure ()]
    -- the row's class-3 shape: a host failure past the pre-check is an implementation error, not caught by `liTry`
    let outside : TacticM Unit := tacticHost .localHint (throwError "Tactic `apply` failed: could not unify")
    raises "apply past the pre-check" liIsImplError (liTry outside)
    raises "apply past the pre-check, under first" liIsImplError (liFirst #[outside, pure ()])
    setGoals saved
  exact ⟨h 3, hq⟩

/-! ## `resolveHint` (the `core` hints carry their term): a `Hint Resolve` entry's term applied after
the conclusion's `isDefEq` pre-check. The probe pair: Coq's `solve [trivial]` closes `0 <> S n` — `n_Sn`'s
conclusion `?n <> S ?n` does not unify with it (the ordinary failure, so the next hint), `O_S`'s does — and fails on
`1 <> 0` (no hint's conclusion unifies); here the same through the entries' terms, the class-1 shape at `n_Sn_hint`'s
pre-check and the class-3 shape of the row. -/
example (n : Nat) : ¬ (0 : Nat) = Nat.succ n := by
  run_tac do
    let saved ← getGoals
    let some nSn := (← liCoreHints (some ``Not)).find? (·.decl == ``n_Sn_hint) | throwError "n_Sn_hint is not registered"
    let some oS := (← liCoreHints (some ``Not)).find? (·.decl == ``O_S_hint) | throwError "O_S_hint is not registered"
    unless nSn.kind == .resolve && oS.kind == .resolve do throwError "the two hints should be `resolve` entries"
    let g ← mkFreshExprSyntheticOpaqueMVar (← getMainTarget)
    setGoals [g.mvarId!]
    -- the pattern matches (`¬ _ = _ + 1`), the conclusion `¬ ?n = ?n + 1` does not unify with `¬ 0 = n.succ`: class 1
    raises "n_Sn_hint's pre-check" (fun e => liIsNoMatch e && (liMessageText e.toMessageData).startsWith "trivial: the hint `RefinedC.Lithium.n_Sn_hint`'s conclusion") (liRunCoreHint nSn)
    liFirst #[liRunCoreHint nSn, liRunCoreHint oS]
    unless (← getUnsolvedGoals).isEmpty do throwError "O_S_hint should close `¬ 0 = n.succ`"
    -- the row's class-3 shape: a host failure past the pre-check is an implementation error, not caught by `liTry`
    let outside : TacticM Unit := tacticHost .resolveHint (throwError "Tactic `apply` failed: could not unify")
    raises "apply past the pre-check" liIsImplError (liTry outside)
    setGoals saved
  run_tac liSolve liTrivial

end RefinedC.Tactics.Tests
