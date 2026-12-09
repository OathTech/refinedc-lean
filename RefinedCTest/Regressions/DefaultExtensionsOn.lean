import RefinedC
open scoped RefinedC.Lithium

/-! `import RefinedC`, which a default-mode project's modules and a hand-written Lean file import, brings in the
extensions: the goals that stay open in `CompatExtensionsOff` close here, with no further import. The multiset
library is the exception: neither root loads it. -/
namespace RefinedC.Tests.DefaultExtensionsOn
open RefinedC.Caesium RefinedC.Lithium RefinedC.Typing
open Lean Elab Meta Tactic

/-- `RefinedC.LeanSupport.List`: the `List.reverse_cons` rewrite. -/
example {α : Type} (xs ys : List α) (x : α) : xs.reverse ++ x :: ys = (x :: xs).reverse ++ ys := by
  run_tac liAutorewrite `lithium_rewrite
  rfl

/-- `RefinedC.LeanSupport.GroundBounds`: a closed bound is a numeral for `lia`. -/
example (i : Int) (_small : i < 64) : i ≤ max_int u64 := by liLia

example (n : Int) (_h : n < 2147483647) : n + 1 ≤ max_int i32 := by solve_goal

/-- A failure on a closed bound that does not hold carries no advice to import the module: it is loaded. -/
example : True := by
  run_tac do
    let saved ← getGoals
    let g ← mkFreshExprSyntheticOpaqueMVar (← Tactic.elabTerm (← `(∀ n : Int, n < 2147483647 → n + 2 ≤ max_int i32)) none)
    let (_, g) ← g.mvarId!.intros
    setGoals [g]
    match ← tryCatch (do liLia; pure none) (fun e => pure (some e)) with
    | none => throwError "a false bound must not close"
    | some e =>
      if ((← e.toMessageData.toString).splitOn "GroundBounds").length > 1 then
        throwError "no advice is expected where the module is loaded"
    setGoals saved
  trivial

section
open RefinedC.Iris _root_.Iris
variable {GF : BundledGFunctors} [TypeG GF] (v : val) (b : Bool)

include v b in
/-- `RefinedC.LeanSupport.BoolArith`: the search finds a rule for unary `-` and `~` on a `boolean`. -/
example : True := by
  run_tac withMainContext do
    let GF := mkIdent `GF; let v := mkIdent `v; let b := mkIdent `b
    for op in [← `(NegOp), ← `(NotIntOp)] do
      let goal ← Tactic.elabTerm
        (← `(TypedUnOp (GF := $GF) $v (($b @@ boolean i32).ty_own_val $v) $op (IntOp i32))) none
      if (← liSynthInstance goal).isNone then throwError "a rule is expected for {goal}"
  trivial

variable (x k : Int)

include v x k in
/-- `RefinedC.LeanSupport.ArithShift`: `>>` on two integers is typed by the rule without the sign premise. -/
example : True := by
  run_tac withMainContext do
    let GF := mkIdent `GF; let v := mkIdent `v; let x := mkIdent `x; let k := mkIdent `k
    let goal ← Tactic.elabTerm (← `(TypedBinOp (GF := $GF) $v ($v ◁ᵥ $x @@ int i32) $v ($v ◁ᵥ $k @@ int i32)
      ShrOp (IntOp i32) (IntOp i32))) none
    let some e ← liSynthInstance goal | throwError "the search must find a rule for {goal}"
    unless (← instantiateMVars e).getAppFn.isConstOf ``RefinedC.LeanSupport.ArithShift.type_shr_aligned_inst do
      throwError "the rule for `>>` must be the extension's; got {e}"
  trivial
end

/-- Every extension module is loaded, and the multiset library is not. -/
example : True := by
  run_tac do
    let loaded := (← getEnv).header.moduleNames
    for m in [`RefinedC.LeanSupport.List, `RefinedC.LeanSupport.GroundBounds, `RefinedC.LeanSupport.PointerComparison,
        `RefinedC.LeanSupport.BytewiseAlive, `RefinedC.LeanSupport.BoolArith, `RefinedC.LeanSupport.ArithShift] do
      unless loaded.contains m do throwError "`import RefinedC` does not load {m}"
    if loaded.contains `RefinedC.Lithium.Multiset then throwError "`import RefinedC` loads the multiset library"
  trivial

end RefinedC.Tests.DefaultExtensionsOn
