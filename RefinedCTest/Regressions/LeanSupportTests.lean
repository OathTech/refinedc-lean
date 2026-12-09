import RefinedC.Compat
import RefinedC.LeanSupport.List
open scoped RefinedC.Lithium

/-! The list extension (`RefinedC.LeanSupport.List`, imported here over the port alone, as a compat source names it)
composes with the ported rewrite rules. `CompatExtensionsOff` is the control: without the import the same goals stay
open. -/
namespace RefinedC.Tests
open RefinedC.Lithium

theorem reverse_cons_append {α : Type} (xs ys : List α) (x : α) :
    xs.reverse ++ x :: ys = (x :: xs).reverse ++ ys := by
  run_tac liAutorewrite `lithium_rewrite
  rfl

theorem reverse_nested {α : Type} (xs ys : List α) (x y : α) :
    (x :: y :: xs).reverse ++ ys = xs.reverse ++ y :: x :: ys := by
  run_tac liAutorewrite `lithium_rewrite
  rfl

end RefinedC.Tests

/--
error: omega could not prove the goal:
No usable constraints found. You may need to unfold definitions so `omega` can see linear arithmetic facts about `Nat` and `Int`, which may also involve multiplication, division, and modular remainder by constants.
-/
#guard_msgs in
example : (1 : Int) ∈ ([] : List Int) := by
  liAllGoals (simp_all <;> omega)
