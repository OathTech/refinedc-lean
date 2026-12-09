import RefinedC.Lithium.Multiset
import RefinedC

/-!
# `multiset_solver` (`RefinedC/Lithium/Multiset.lean`, the opt-in Mathlib module)

The goals `examples/paper_example_2_2.c`'s hole gives it, a cancellation, and its failure: ordinary, so `liTry` and
`liFirst` go on, and never a goal left behind. Tests, never proofs: a failing `example` fails the build.
-/

namespace RefinedC.Lithium.Multiset.Tests
open RefinedC.Caesium RefinedC.Lithium

/-! ## The six goals of `free` -/
example (n x : Nat) (s : gmultiset Nat) (_ : {x} + s ≠ ∅) (_ : ∀ k, k ∈ s → x ≤ k) (_ : (n : Int) ≤ x)
    (k : Nat) (_ : k ∈ {x} + s) : n ≤ k := by multiset_solver
example (n x : Nat) (s : gmultiset Nat) (_ : {x} + s ≠ ∅) : {n} + ({x} + s) ≠ ∅ := by multiset_solver
example (n x : Nat) (s : gmultiset Nat) : {n} + ({x} + s) = {x} + ({n} + s) := by multiset_solver
example (n x : Nat) (s : gmultiset Nat) (_ : ∀ k, k ∈ s → x ≤ k) (_ : ¬ (n : Int) ≤ x)
    (k : Nat) (_ : k ∈ {n} + s) : x ≤ k := by multiset_solver
example (n : Nat) (cs : gmultiset Nat) (_ : ¬ cs ≠ ∅) : {n} + cs ≠ ∅ := by multiset_solver

/-! ## Beyond them -/
example (n : Int) (m : gmultiset Int) : (m + {n}) - {n} = m := by multiset_solver
example (a b : Nat) (m : gmultiset Nat) : m + {a} + {b} = {b} + (m + {a}) := by multiset_solver
example (a : Nat) (m : gmultiset Nat) : a ∈ m + {a} := by multiset_solver

/-! ## Failure: ordinary, the goal as it came -/

/-- error: multiset_solver: could not solve the goal -/
#guard_msgs in
example (n : Nat) (m : gmultiset Nat) : m = {n} + m := by multiset_solver

-- the failure is the port's ordinary one (class 1), which `liTry` and `liFirst` catch
open Lean Elab Term Meta in
run_cmd Command.liftTermElabM do
  let goal ← mkFreshExprMVar (← elabTerm (← `(∀ (n : Nat) (m : gmultiset Nat), m = {n} + m)) none)
  let failure ← tryCatch (do discard <| Tactic.run goal.mvarId! (Tactic.evalTactic (← `(tactic| multiset_solver))); pure none)
    (fun e => pure (some e))
  match failure with
  | some e => unless liIsNoMatch e do throwError "multiset_solver: not the ordinary failure: {e.toMessageData}"
  | none => throwError "multiset_solver on an unprovable goal should fail"

end RefinedC.Lithium.Multiset.Tests
