import RefinedC

/-!
# `set_solver` (`RefinedC/Tactics/SetSolver.lean`)

The goals the corpus gives it (the holes of `examples/reverse.c`, `tutorial/t08_tree.c` and
`tutorial/t11_tree_set.c`), the set operations it reads, and its failure: ordinary, so `liTry` and `liFirst` go on,
and never a goal left behind. Tests, never proofs: a failing `example` fails the build.
-/

namespace RefinedC.Tactics.Tests.SetSolver
open RefinedC.Caesium RefinedC.Lithium

/-! ## Sets: `gset` -/
example (k : Int) : ({k} : gset Int) ≠ ∅ := by set_solver
example (k : Int) (sl sr : gset Int) : sl ∪ {k} ∪ sr ≠ ∅ := by set_solver
example (x : Int) (a b : gset Int) : {x} ∪ (a ∪ {x} ∪ b) = a ∪ {x} ∪ b := by set_solver
example (k : Int) : ({k} : gset Int) = ∅ ∪ {k} ∪ ∅ := by set_solver
example (n : Int) (s : gset Int) : n ∈ s ∪ {n} := by set_solver
example (n : Int) (s : gset Int) : decide (n ∈ s ∪ {n}) = true := by set_solver
example (s t : gset Int) (k : Int) (h : s = t ∪ {k}) : k ∈ s := by set_solver
example (s : gset Int) (k : Int) : s \ {k} ∪ {k} = s ∪ {k} := by set_solver
example (s t : gset Int) (k : Int) : k ∈ s ∩ t → k ∈ t := by set_solver
example (s : gset Int) (k m : Int) : m ∈ insert k s → m ≠ k → m ∈ s := by set_solver
example (k : Int) : set_Forall (fun i => i < k) (∅ : gset Int) := by set_solver
example (k m : Int) (s : gset Int) (h : set_Forall (fun i => i < k) s) (hm : m ∈ s) : m ≤ k := by set_solver

/-! ## Lists: the membership equivalences of `member` and `member_rec` -/
example (x n : Int) (l l2 : List Int) (H : n ∈ l ↔ n ∈ x :: l2) (h : ¬ x = n) : n ∈ l ↔ n ∈ l2 := by set_solver
example (x : Int) (l l2 : List Int) (H : x ∈ l ↔ x ∈ x :: l2) : true = true ↔ x ∈ l := by set_solver
example (n : Int) (l : List Int) (H : n ∈ l ↔ n ∈ []) : false = true ↔ n ∈ l := by set_solver
example (n x : Int) (l2 : List Int) (b : Bool) (h : ¬ x = n) (H : b = true ↔ n ∈ l2) :
    b = true ↔ n ∈ x :: l2 := by set_solver
example (n : Int) (l1 l2 : List Int) : n ∈ l1 ++ l2 ↔ n ∈ l2 ++ l1 := by set_solver

/-! ## Failure: ordinary, the goal as it came -/

/-- error: set_solver: could not solve the goal -/
#guard_msgs in
example (s : gset Int) (k : Int) : k ∈ s := by set_solver

/-- error: set_solver: could not solve the goal -/
#guard_msgs in
example (s t : gset Int) : s ∪ t = s := by set_solver

example (s : gset Int) (k : Int) (h : k ∈ s) : k ∈ s := by
  liTry set_solver  -- closes it
example (s : gset Int) (k : Int) (h : k ∈ s ∧ True) : k ∈ s := by
  liFirst | (revert h; set_solver)
example (s t : gset Int) (k : Int) (h : k ∈ t) : k ∈ s ∨ k ∈ t := by
  liFirst | (clear h; set_solver) | exact Or.inr h  -- fails: `liFirst` takes the next arm on the goal as it came

end RefinedC.Tactics.Tests.SetSolver

/-! # `set_unfold`: membership rewritten to its logical reading in the goal and the hypotheses; the goal left for
the next tactic; no failure when there is nothing to unfold -/
namespace RefinedC.Tactics.Tests.SetUnfold
open RefinedC.Caesium RefinedC.Lithium

example (k m : Int) (s t : gset Int) (h : m ∈ s ∪ {k}) (P : Prop) (hexp : m ∈ s ∨ m = k → m = k ∨ m ∈ t → P) :
    m ∈ insert k t → P := by
  set_unfold
  exact hexp h
example (P : Prop) (s t : gset Int) (h : s = t ∩ s) (hexp : (∀ a, a ∈ s ↔ a ∈ t ∧ a ∈ s) → P) : P := by
  set_unfold
  exact hexp h
example (P : Prop) (s : gset Int) (h : s = ∅) (hexp : (∀ a, ¬ a ∈ s) → P) : P := by
  set_unfold
  exact hexp h
example (P : Prop) (n x : Int) (l l2 : List Int) (H : n ∈ l ↔ n ∈ x :: l2)
    (hexp : (n ∈ l ↔ n = x ∨ n ∈ l2) → (n ∈ l ∨ n ∈ l2) → P) : n ∈ l ++ l2 → P := by
  set_unfold
  exact hexp H
-- nothing to unfold: no failure, the goal as it came
example (a b : Nat) (h : a = b) : a = b := by
  set_unfold
  exact h
-- the trigger of solvers.v:199 reaches the same counterpart
example (k m : Int) (s : gset Int) (hexp : m ∈ s ∨ m = k) : m ∈ s ∪ {k} := by
  set_unfold_trigger
  exact hexp

end RefinedC.Tactics.Tests.SetUnfold
