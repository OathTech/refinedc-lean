import RefinedC.Tactics
import RefinedC.LeanSupport.GroundBounds

/-! Tests for the Lean-native arithmetic preparation (`RefinedC.LeanSupport.GroundBounds`, imported here),
separately from the upstream `reduce_closed_Z` selector. Inspect preparation before a solver can change it. -/

namespace RefinedC.Tactics.Tests.GroundBounds
open Lean Meta Elab Tactic RefinedC.Caesium RefinedC.Lithium
open RefinedC.LeanSupport.GroundBounds

private def requireNoBounds (e : Expr) : MetaM Unit := do
  if (e.find? fun t => t.isConstOf ``Z.pow || t.isConstOf ``min_int ||
      t.isConstOf ``max_int).isSome then
    throwError "closed arithmetic bounds remain: {e}"

theorem unsigned_bound (i : Int) (small : i < 64) : i ≤ max_int u64 := by liLia
theorem signed_bound (x : Int) (nonneg : 0 ≤ x) : min_int i32 ≤ x := by liLia
theorem other_power : Z.pow 3 7 = 2187 := by liLia
theorem negative_base : Z.pow (-3) 3 = -27 := by liLia
theorem zero_exponent : Z.pow (-3) 0 = 1 := by liLia
theorem negative_exponent : Z.pow 3 (-2) = 0 := by liLia

-- A closed bound below a binder still reduces.
theorem under_binder : ∀ n : Int, n < max_int u8 → n ≤ 255 := by
  run_tac do
    prepareGroundBounds
    requireNoBounds (← getMainTarget)
  intro n h
  liLia

-- Retyping hypotheses must preserve their identities and dependent uses.
theorem dependent_hypotheses (x : Int) (h : x ≤ max_int u8)
    (d : {p : x ≤ max_int u8 // p = h}) : x ≤ 255 := by
  run_tac withMainContext do
    let before := (← getLCtx).decls.toList.filterMap (·.map (·.fvarId))
    prepareGroundBounds
    withMainContext do
      let after := (← getLCtx).decls.toList.filterMap (·.map (·.fvarId))
      unless before == after do throwError "preparation changed local identities or order"
      requireNoBounds (← getLocalDeclFromUserName `h).type
      requireNoBounds (← getLocalDeclFromUserName `d).type
  exact d.val

theorem symbolic_power (a b : Int) : Z.pow a b = Z.pow a b := by
  run_tac do
    let before ← getMainTarget
    prepareGroundBounds
    unless before == (← getMainTarget) do throwError "symbolic power changed"
  rfl

theorem symbolic_with_closed_subterm (n : Int) : Z.pow (Z.pow 3 2) n = Z.pow 9 n := by
  run_tac do
    prepareGroundBounds
    let target ← getMainTarget
    let lhs := target.getArg! 1
    unless lhs.isAppOfArity ``Z.pow 2 && (lhs.getArg! 1).isFVar do
      throwError "outer symbolic power changed: {lhs}"
    requireNoBounds (lhs.getArg! 0)
  rfl

theorem metavariable_preservation : True := by
  run_tac do
    let saved ← saveState
    let exponent ← mkFreshExprMVar (mkConst ``Int)
    let power := mkApp2 (mkConst ``Z.pow) (mkIntLit 3) exponent
    let target ← mkEq power (mkIntLit 9)
    let goal ← mkFreshExprSyntheticOpaqueMVar target
    setGoals [goal.mvarId!]
    prepareGroundBounds
    unless target == (← getMainTarget) do throwError "unassigned power changed"
    if ← exponent.mvarId!.isAssigned then throwError "preparation assigned an operand"
    exponent.mvarId!.assign (mkIntLit 2)
    prepareGroundBounds
    requireNoBounds (← getMainTarget)
    saved.restore
  trivial

-- Arithmetic preparation owns its reduction settings, then restores the caller's.
theorem ambient_opacity : Z.pow 3 7 = 2187 := by
  run_tac do
    let power := (← getMainTarget).getArg! 1
    withTransparency .reducible <| withCanUnfoldPred (fun _ _ => pure false) do
      unless (← whnf power).isAppOfArity ``Z.pow 2 do
        throwError "fixture did not block unfolding"
      prepareGroundBounds
      requireNoBounds (← getMainTarget)
      unless (← getTransparency) == .reducible do throwError "transparency leaked"
      unless (← whnf power).isAppOfArity ``Z.pow 2 do
        throwError "preparation leaked its unfolding predicate"
  rfl

theorem false_bound_stays_open (x : Int) (h : max_int u8 < x) : ¬ x ≤ max_int u8 := by
  fail_if_success have : x ≤ max_int u8 := by liLia
  exact Int.not_le.mpr h

end RefinedC.Tactics.Tests.GroundBounds
