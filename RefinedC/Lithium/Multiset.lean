import RefinedC.Lithium.LeanSupport.MathlibImports
import RefinedC.Caesium.LeanSupport.Forall2
import RefinedC.Lithium.base

/-!
Finite multisets for RefinedC annotation models.

Upstream's `gmultiset` is represented by Mathlib's `Multiset`. Annotation ports
use `{n}` for one occurrence and `+` for additive union. Mathlib's `≤` compares
multiplicities; its `⊆` compares membership only. No Iris collection instances
are installed on this type.

`multiset_solver` [USER 2026-11-26] is a Lean counterpart of stdpp's tactic of that name (`gmultiset.v`), so that an
annotation can name it where upstream's does. It is not stdpp's algorithm (`multiset_unfold` to multiplicities, then
`naive_solver lia`). It is one bounded pass: introduce, rewrite the goal and the hypotheses with `simp_all` after
moving every added singleton to the front as a `::ₘ`, then close each remaining goal by `omega` or `grind`. It closes
the goal or fails with the port's ordinary failure, which `liTry` and `liFirst` catch; it never leaves a goal.
-/

namespace RefinedC.Lithium.Multiset

universe u

/-- Upstream-facing name for Mathlib's finite multiset, preserving multiplicities. -/
abbrev gmultiset (α : Type u) := _root_.Multiset α

/-- `Multiset.singleton_add` with the singleton on the right. -/
theorem multiset_solver_add_singleton {α : Type u} (s : _root_.Multiset α) (a : α) : s + {a} = a ::ₘ s := by
  rw [_root_.Multiset.add_comm, _root_.Multiset.singleton_add]

open Lean Elab Tactic in
/-- The `multiset_solver` counterpart (the module's header): the one pass, every failure of it other than the host's
resource stops reported as the port's ordinary failure on the restored state. -/
def multisetSolverTactic : TacticM Unit := focus do
  let saved ← saveState
  try
    evalTactic (← `(tactic|
      ((repeat intro);
       (try simp_all [_root_.Multiset.empty_eq_zero, _root_.Multiset.singleton_add, multiset_solver_add_singleton,
         _root_.Multiset.cons_add, _root_.Multiset.add_cons, _root_.Multiset.cons_swap]);
       all_goals first | omega | grind)))
    unless (← getUnsolvedGoals).isEmpty do throwError "goals remain"
  catch e =>
    if e.isInterrupt || e.isRuntime then throw e
    saved.restore
    RefinedC.Lithium.liNoMatch m!"multiset_solver: could not solve the goal"

/-- stdpp's `multiset_solver` (the counterpart `multisetSolverTactic`). -/
scoped elab (name := multiset_solver_tactic) "multiset_solver" : tactic =>
  Lean.Elab.Tactic.withoutRecover multisetSolverTactic

end RefinedC.Lithium.Multiset
