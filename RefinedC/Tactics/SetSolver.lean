import RefinedC.Lithium

/-!
# `set_solver` and `set_unfold`: Lean counterparts of stdpp's tactics of those names (`sets.v`)

[USER 2026-11-26] Added so that an annotation can name `set_solver` where upstream's does. It is not stdpp's
algorithm (`set_unfold` through the `SetUnfold` class hierarchy, then `naive_solver`). It is one bounded pass:
introduce, rewrite membership in the goal and the hypotheses to its logical reading with `simp_all`, then close each
remaining goal by `omega` or `grind`. Membership is read through `∪`, `∩`, `\`, `{k}`, `∅` and `insert` on the
dictionary's `gset` (`Std.ExtTreeSet`), an equation between two such sets as membership in both, and membership in a
list through the host's own simp lemmas.

It closes the goal or fails with the port's ordinary failure, which `liTry` and `liFirst` catch as Ltac's `try` and
`first` catch a failing `set_solver`. It never leaves a goal.

`set_unfold` is the rewriting step alone (`setUnfoldTactic`, at the end of this file), registered into
`li_set_unfold_ref`.
-/

namespace RefinedC.Tactics
open Lean Elab Tactic RefinedC.Lithium

section
variable {α : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]

/-- stdpp `elem_of_singleton`. -/
theorem set_solver_mem_singleton {a k : α} : a ∈ ({k} : Std.ExtTreeSet α cmp) ↔ a = k := by
  show a ∈ (∅ : Std.ExtTreeSet α cmp).insert k ↔ a = k
  rw [Std.ExtTreeSet.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
  simp [Std.ExtTreeSet.not_mem_empty, eq_comm]

/-- Membership in `insert k s`, the class method's spelling. -/
theorem set_solver_mem_insert {a k : α} {s : Std.ExtTreeSet α cmp} : a ∈ insert k s ↔ a = k ∨ a ∈ s := by
  show a ∈ s.insert k ↔ a = k ∨ a ∈ s
  rw [Std.ExtTreeSet.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq, eq_comm]

omit [Std.LawfulEqCmp cmp] in
/-- Membership in `s \ t`, the class method's spelling. -/
theorem set_solver_mem_sdiff {a : α} {s t : Std.ExtTreeSet α cmp} : a ∈ s \ t ↔ a ∈ s ∧ a ∉ t :=
  Std.ExtTreeSet.mem_diff_iff

/-- stdpp `set_eq`: two sets are equal when they have the same members. -/
theorem set_solver_ext_iff {s t : Std.ExtTreeSet α cmp} : s = t ↔ ∀ a, a ∈ s ↔ a ∈ t :=
  ⟨fun h _ => h ▸ Iff.rfl, Std.ExtTreeSet.ext_mem⟩
end

/-- The `set_solver` counterpart (the module's header): the one pass, every failure of it other than the host's
resource stops reported as the port's ordinary failure on the restored state. -/
def setSolverTactic : TacticM Unit := focus do
  let saved ← saveState
  try
    evalTactic (← `(tactic|
      ((repeat intro);
       (try simp_all [set_solver_mem_singleton, set_solver_mem_insert, set_solver_mem_sdiff, set_solver_ext_iff,
         Std.ExtTreeSet.mem_union_iff, Std.ExtTreeSet.mem_inter_iff, Std.ExtTreeSet.not_mem_empty]);
       all_goals first | omega | grind)))
    unless (← getUnsolvedGoals).isEmpty do throwError "goals remain"
  catch e =>
    if e.isInterrupt || e.isRuntime then throw e
    saved.restore
    liNoMatch m!"set_solver: could not solve the goal"

/-- stdpp's `set_solver` (the counterpart `setSolverTactic`). -/
scoped elab (name := set_solver_tactic) "set_solver" : tactic => withoutRecover setSolverTactic

/-- The `set_unfold` counterpart (stdpp `sets.v`, registered into `li_set_unfold_ref`): membership in the goal and in
every hypothesis rewritten to its logical reading, and nothing else — `∪`, `∩`, `\\`, `{k}`, `∅` and `insert` on the
dictionary's `gset`, an equation between two such sets as membership in both (`X = ∅` as no member, through `P ↔ False` read as `¬ P`), `::`, `++` and
`[]` on lists. A rewriting step like upstream's: it does not fail when there is nothing to unfold and it leaves the
goal for the tactic that follows. Two differences from stdpp's: the host's `simp only` closes a goal it rewrites to
`True` or under a hypothesis it rewrites to `False`, where Coq's leaves `x = x` or the hypothesis standing, so a
script sequences it with `<;>`; and `⊆`, `##`, `dom` and `filter` are not read. -/
def setUnfoldTactic : TacticM Unit := focus do
  evalTactic (← `(tactic|
    try simp only [set_solver_mem_singleton, set_solver_mem_insert, set_solver_mem_sdiff,
      Std.ExtTreeSet.mem_union_iff, Std.ExtTreeSet.mem_inter_iff, Std.ExtTreeSet.not_mem_empty,
      set_solver_ext_iff, iff_false, false_iff,
      List.mem_cons, List.mem_append, List.not_mem_nil] at *))

/-- stdpp's `set_unfold` (the counterpart `setUnfoldTactic`). -/
scoped elab (name := set_unfold_tactic) "set_unfold" : tactic => withoutRecover setUnfoldTactic

end RefinedC.Tactics
