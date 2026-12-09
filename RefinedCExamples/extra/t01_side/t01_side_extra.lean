import RefinedC.Typing
/-!
# The consumer's side file for `t01_side.c`

Imported by the printed modules of `t01_side.c` through its `//@rc::import t01_side_extra from RefinedCExamples.extra.t01_side`
(the recipe copies this file beside them, as the corpus leg copies a source's side files): the definitions the
specifications name, the side lemmas the proofs' `rc::tactics` items apply (upstream's `rc::lemmas` style), and the
hook override upstream's side files set with `Ltac can_solve_hook ::= …` — here `initialize` on the port's hook ref,
the consumer's registration, which holds for every module importing this file (the hooks' caveat, `RefinedC/Lithium/hooks.lean`).
-/
open Lean Elab Tactic RefinedC.Lithium
-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.extra.t01_side.t01_side_extra

/-- The smaller of two integers, the consumer's own spelling (the automation's solver does not open it). -/
def smaller (a b : Int) : Int := if a < b then a else b

/-- The side lemmas, in the shape of the side conditions `pick_smaller`'s two returns leave. -/
theorem smaller_of_lt {a b : Int} (h : a < b) : a = smaller a b := by simp [smaller, h]
theorem smaller_of_not_lt {a b : Int} (h : ¬ a < b) : b = smaller a b := by simp [smaller, h]

/-- A strict order the specification requires, the consumer's own spelling, sealed against the automation: on a plain
definition the solver's `refined_solver` closes `a < b` from `below a b` by `fast_done`'s `assumption` through the
definition (the host's `isDefEq` at default transparency, as Coq's conversion does on a transparent, `simpl never` or
`Opaque` definition — `Opaque` is a strategy hint and seals nothing), so the override would have nothing to show. The
attribute `irreducible` seals it: the solver then fails at level 0, as Coq's does only on a `Qed`-sealed (or
module-sealed) definition — and
only an explicit `unfold` opens it. `simpl_never` is upstream's `Arguments below : simpl never` registration for a
spec-level definition, which decides nothing here (`simpl` leaves a definition whose body is no fix or match either
way). -/
@[irreducible] def below (a b : Int) : Prop := a < b

simpl_never below

/-- The hook override (`hooks.v:7`'s `can_solve_hook`, upstream's side files' `Ltac can_solve_hook ::= …`): the
consumer's definitions opened in the goal and the context (Coq's `unfold below in *`, the dictionary's
`liUnfoldInAll`), then the automation's own solver (`solve_goal`, the typing's default for this hook). Exercised by
`liCase`'s branch pruning (`interpreter.v:1120`, `try by [exfalso; can_solve]`): `first_below`'s else branch is closed
from `below a b` and `¬ a < b` only with the definition opened; with the typing's default hook the branch stays, its
return leaves the side condition `b = a`, and the proof stops at `print_sidecondition_goal`. -/
def consumer_can_solve_hook : TacticM Unit := withoutRecover do
  liUnfoldInAll #[``below]
  solve_goal

initialize RefinedC.Lithium.can_solve_hook_ref.set consumer_can_solve_hook
end RefinedCExamples.extra.t01_side.t01_side_extra
