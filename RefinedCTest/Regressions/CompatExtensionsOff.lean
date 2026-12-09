import RefinedC.Compat
open scoped RefinedC.Lithium

/-! `import RefinedC.Compat`, which a compat project's modules import, brings in no extension: the
`List.reverse_cons` rewrite of `RefinedC.LeanSupport.List`, the ground-bound preparation of
`RefinedC.LeanSupport.GroundBounds`, the unary rules for booleans of `RefinedC.LeanSupport.BoolArith` and the shift
rule of `RefinedC.LeanSupport.ArithShift` are off, and no module of `RefinedC.LeanSupport` is loaded. The same goals
close in `DefaultExtensionsOn`, under `import RefinedC`, and in `LeanSupportTests`, `RefinedCTest.Tactics.GroundBounds`
and `BoolArithTests`, which import one extension each.

With the ground-bound preparation off, a failure on a goal that holds a closed bound says how to turn it on; a
failure on another goal does not. -/
namespace RefinedC.Tests.CompatExtensionsOff
open RefinedC.Caesium RefinedC.Lithium RefinedC.Typing
open Lean Elab Meta Tactic

example {α : Type} (xs ys : List α) (x : α) : xs.reverse ++ x :: ys = (x :: xs).reverse ++ ys := by
  fail_if_success (run_tac liAutorewrite `lithium_rewrite; rfl)
  simp

example : ∀ i : Int, i < 64 → True := by
  intro i _small
  fail_if_success have : i ≤ max_int u64 := by liLia
  trivial

/-- Runs `check` on the message with which `t` fails on a fresh goal `ty`, its binders introduced. -/
private def onFailure (ty : TSyntax `term) (what : String) (t : TacticM Unit) (check : String → TacticM Unit) :
    TacticM Unit := do
  let saved ← getGoals
  let g ← mkFreshExprSyntheticOpaqueMVar (← Tactic.elabTerm ty none)
  let (_, g) ← g.mvarId!.intros
  setGoals [g]
  match ← tryCatch (do t; pure none) (fun e => pure (some e)) with
  | none => throwError "{what}: expected to fail on {ty}"
  | some e => check (← e.toMessageData.toString)
  setGoals saved

private def hint : String := "add `//@rc::import GroundBounds from RefinedC.LeanSupport (for proofs only)`"

/-- The three places a user meets the failure: the `lia` counterpart itself, `solve_goal`, and the printout of a side
condition that the generated proof's tail could not solve. -/
private def reporters : List (String × TacticM Unit) :=
  [("lia", liLia), ("solve_goal", solve_goal), ("print_sidecondition_goal", print_sidecondition_goal (mkStrLit "f"))]

example : True := by
  run_tac do
    for (what, t) in reporters do
      -- a closed bound that the preparation would turn into a numeral: the hint
      onFailure (← `(∀ n : Int, n < 2147483647 → n + 1 ≤ max_int i32)) what t fun m => do
        unless (m.splitOn hint).length > 1 do throwError "{what}: the hint is expected in: {m}"
      -- an unrelated goal, and a bound that is not closed (the preparation would leave it): no hint
      for ty in [← `(∀ n : Int, n < 5 → n + 1 ≤ 3), ← `(∀ (it : int_type) (n : Int), n < 5 → n ≤ max_int it)] do
        onFailure ty what t fun m => do
          if (m.splitOn "GroundBounds").length > 1 then throwError "{what}: no hint is expected in: {m}"
  trivial

/-- The `lia` counterpart's failure keeps its wording and its class: an ordinary failure, which `liTry` catches,
leaving the goal. -/
example : True := by
  run_tac do
    let ty ← `(∀ n : Int, n < 2147483647 → n + 1 ≤ max_int i32)
    onFailure ty "lia" liLia fun m => do
      unless m.startsWith "No applicable tactic." do throwError "the head of the message: {m}"
    let saved ← getGoals
    let g ← mkFreshExprSyntheticOpaqueMVar (← Tactic.elabTerm ty none)
    let (_, g) ← g.mvarId!.intros
    setGoals [g]
    liTry liLia
    unless (← getUnsolvedGoals) == [g] do throwError "`liTry lia` should leave the goal"
    setGoals saved
  trivial

section
open RefinedC.Iris _root_.Iris
variable {GF : BundledGFunctors} [TypeG GF] (v : val) (b : Bool)

include v b in
/-- As upstream: no rule types unary `-` or `~` on a `boolean`. `RefinedC.LeanSupport.BoolArith` adds the two. -/
example : True := by
  run_tac withMainContext do
    let GF := mkIdent `GF; let v := mkIdent `v; let b := mkIdent `b
    for op in [← `(NegOp), ← `(NotIntOp)] do
      let goal ← Tactic.elabTerm
        (← `(TypedUnOp (GF := $GF) $v (($b @@ boolean i32).ty_own_val $v) $op (IntOp i32))) none
      if let some e ← liSynthInstance goal then throwError "no rule is expected for {goal}; found {e}"
  trivial

variable (x k : Int)

include v x k in
/-- As upstream: `>>` on two integers is typed by `type_shr_int_int_inst`, which asks for a nonnegative left
operand. `RefinedC.LeanSupport.ArithShift` registers its rule ahead of it. -/
example : True := by
  run_tac withMainContext do
    let GF := mkIdent `GF; let v := mkIdent `v; let x := mkIdent `x; let k := mkIdent `k
    let goal ← Tactic.elabTerm (← `(TypedBinOp (GF := $GF) $v ($v ◁ᵥ $x @@ int i32) $v ($v ◁ᵥ $k @@ int i32)
      ShrOp (IntOp i32) (IntOp i32))) none
    let some e ← liSynthInstance goal | throwError "the search must find a rule for {goal}"
    unless (← instantiateMVars e).getAppFn.isConstOf ``type_shr_int_int_inst do
      throwError "the rule for `>>` must be upstream's; got {e}"
  trivial
end

/-- No extension module is in this module's import closure. -/
example : True := by
  run_tac do
    for m in (← getEnv).header.moduleNames do
      if (`RefinedC.LeanSupport).isPrefixOf m || m == `RefinedC.Lithium.Multiset || m == `RefinedC then
        throwError "`import RefinedC.Compat` loads {m}"
  trivial

end RefinedC.Tests.CompatExtensionsOff
