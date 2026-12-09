import RefinedC
import RefinedC.Typing.GeneratedScript

/-!
# A hand-written type, rule, function, specification and proof

The file that `docs/WRITING-LEAN.md` walks through: everything a generated code, specification and proof module
holds, written by hand in one file, with a refinement type and a typing rule of its own. It is a test module, so the
build elaborates it and `lake check` replays it.

* `pos_int`: a refinement type built from the library's `int` and `constrained`.
* `subsume_int_pos`: a subsumption rule for it, registered as the library's rules are.
* `impl_id_pos`: the Caesium code of `int id_pos(int a) { return a; }`.
* `type_of_id_pos`: its specification, an `int` that is positive in, a `pos_int` out.
* `type_id_pos`: the proof; `generated_script` is the script a generated proof module would have.
-/

namespace RefinedCTest.Guide.HandWritten
-- The first three namespaces are needed together: `int`, `@@`, `◁ᵥ` and the type record are `RefinedC.Iris`'s,
-- `constrained`, `typed_function` and the rules are `RefinedC.Typing`'s, the code is `RefinedC.Caesium`'s.
-- `RefinedC.Lithium` has `subsume`, `LiModal` and the tactic words; `Iris`, `Iris.BI` and `Iris.ProofMode` are
-- iris-lean's (`IProp`, `⊢`, `⌜ ⌝`, the `i`-tactics).
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI Iris.ProofMode

section types
variable {GF : BundledGFunctors} [TypeG GF]

/-- A positive integer of the C type `it`, refined by the integer held: `n @@ int it` together with `0 < n`. -/
def pos_int (it : int_type) : RType GF Int := ⟨fun n => constrained (n @@ int it) iprop(⌜0 < n⌝)⟩

/-- A value that is an `int` holding `n` is a `pos_int` holding `m x`, for an `x` that the rule's premise chooses,
when `n = m x` and `0 < n`. The statement has the shape of the library's subsumption rules
(`subsume_int_boolean_val` in `RefinedC/Typing/IntExtras.lean`): the premise is what remains to be proved, `T` is the
continuation. -/
theorem subsume_int_pos {A : Type} (M : LiModal GF) (v : val) (n : Int) (m : A → Int) (it : int_type)
    (T : A → IProp GF) :
    iprop(∃ x, ⌜n = m x⌝ ∗ ⌜0 < n⌝ ∗ T x) ⊢
    subsume (v ◁ᵥ n @@ int it) M (fun x => v ◁ᵥ (m x) @@ pos_int it) T := by
  unfold subsume
  iintro ⟨%x, %he, %hpos, HT⟩ Hv
  subst n
  iapply M.li_modal_intro
  iexists x; iframe HT
  dsimp only [with_refinement_mk, pos_int, constrained, own_constrained, persistent_own_constraint]
  iframe Hv %hpos

/-- The registration. `[instance …]` turns the entailment into an instance of the rule class (`Subsume`); the
attribute line makes it an instance at upstream's cost scale (`1001 - cost`) and, with `li_instance`, a rule that the
proof search matches as upstream does. Without `li_instance` the search does not use this rule. -/
@[reducible] def subsume_int_pos_inst := [instance subsume_int_pos]
attribute [instance 1001 - 0, li_instance] subsume_int_pos_inst
end types

section code
/-- `int id_pos(int a) { return a; }`, as the frontend prints a function, without the location information: one
argument slot of `int`'s layout, no locals, one block that returns the value read from the slot. -/
def impl_id_pos : function := {
  f_args := [("a", it_layout i32)],
  f_local_vars := [],
  f_init := "#0",
  f_code := (
    <[ "#0" :=
      Return (use{IntOp i32} ("a"))
    ]> ∅
  )
}
end code

section spec
variable {GF : BundledGFunctors} [TypeG GF]

/-- For every `n`: an argument of type `n @@ int i32` and the precondition `0 < n`; the result has type
`n @@ pos_int i32`. In C: `rc::parameters("n : Z")`, `rc::args("n @ int<i32>")`, `rc::requires("{0 < n}")`,
`rc::returns("n @ pos_int<i32>")`. -/
def type_of_id_pos : Int → FnParams GF :=
  fn(∀ n : Int; (n @@ (int (i32))); ⌜0 < n⌝)
    → ∃ () : Unit, (n @@ (pos_int (i32))); True

/-- The proof. `start_function` introduces the parameter and the argument's location, `split_blocks` takes the loop
invariants (none), and `liRepeat liRStep` runs the automation on the one block. Returning needs `subsume_int_pos`;
its side condition `0 < n` is closed from the precondition on the way, so nothing is left for the stages that a
generated proof module has after this point (`generated_script` below). -/
theorem type_id_pos :
    ⊢ typed_function (GF := GF) impl_id_pos type_of_id_pos := by
  start_function "id_pos" (n) => arg_a
  split_blocks ((
    ∅
  ) : gmap label (IProp GF)) (
    ([] : List Prop)
  )
  · liRepeat liRStep

/-- The same specification without its precondition, which the function does not meet. -/
def type_of_id_pos_no_precondition : Int → FnParams GF :=
  fn(∀ n : Int; (n @@ (int (i32))); True)
    → ∃ () : Unit, (n @@ (pos_int (i32))); True

/-- The script of a generated proof module for this function, as one tactic. After the automation's run it reports a
block that got stuck (`print_typesystem_goal`), runs the pure solver on the side conditions the rules left and
reports one it could not solve (`print_sidecondition_goal`), then deals with what is still shelved. Those stages are
the library's tactic `generated_proof_script` (`RefinedC/Typing/GeneratedScript.lean`), which takes the function's
name, its blocks' labels and, for a function with `rc::tactics` or `rc::lemmas` items, the list of them. The names
`start_function` introduces (the specification's parameter and the argument's location) are made with `mkIdent`, so
that they are the names as written here and a goal shows them so. -/
local macro "generated_script" : tactic => do
  let (n, arg_a) := (Lean.mkIdent `n, Lean.mkIdent `arg_a)
  `(tactic| (
  start_function "id_pos" ($n:ident) => $arg_a
  split_blocks ((∅) : gmap label (IProp _)) (([] : List Prop))
  generated_proof_script "id_pos" ["#0"]))

/-- The generated script proves the theorem too. -/
example : ⊢ typed_function (GF := GF) impl_id_pos type_of_id_pos := by
  generated_script

/-! A function's `rc::tactics` and `rc::lemmas` items are the script's hints, a list after the blocks' labels. This
function needs none, so a hint given to it changes no goal, and the linter says so. -/

/--
warning: This hint is unused: it changed no goal of id_pos's proof.
  Int.le_refl
Remove the item from the function's `rc::tactics` or `rc::lemmas` annotations.
-/
#guard_msgs in
example : ⊢ typed_function (GF := GF) impl_id_pos type_of_id_pos := by
  start_function "id_pos" (n) => arg_a
  split_blocks ((∅) : gmap label (IProp _)) (([] : List Prop))
  generated_proof_script "id_pos" ["#0"] [
    Int.le_refl,
  ]

/-! What a missing precondition looks like: the rule's side condition is left, and the proof stops with it. -/

/--
error: Cannot solve side condition in function "id_pos" !
Goal:
n : Int
---------------------------------------
0 < n


The automation could not close the goal above, so this theorem is not proved. (Upstream RefinedC admits such a goal, continues and fails at `Qed`; this port stops here.)
-/
#guard_msgs in
example : ⊢ typed_function (GF := GF) impl_id_pos type_of_id_pos_no_precondition := by
  generated_script

/-! The script calls two tactics that do nothing as the library defines them: `sidecond_hook` on every side condition
before the solver, and `unsolved_sidecond_hook` on every one the solver leaves. They are upstream's extension points
(`Ltac sidecond_hook ::= …`); a file redefines one with `macro_rules`, and the script then runs the redefinition. -/

section hooks
local macro_rules | `(tactic| sidecond_hook) => `(tactic| trace "sidecond_hook, redefined")
local macro_rules | `(tactic| unsolved_sidecond_hook) => `(tactic| trace "unsolved_sidecond_hook, redefined")

/--
error: Cannot solve side condition in function "id_pos" !
Goal:
n : Int
---------------------------------------
0 < n


The automation could not close the goal above, so this theorem is not proved. (Upstream RefinedC admits such a goal, continues and fails at `Qed`; this port stops here.)
---
trace: sidecond_hook, redefined
unsolved_sidecond_hook, redefined
-/
#guard_msgs in
example : ⊢ typed_function (GF := GF) impl_id_pos type_of_id_pos_no_precondition := by
  generated_script
end hooks
end spec

/-! Adequacy would connect at `type_id_pos`: `RefinedC.Adequacy.function_adequacy` takes a function, its
specification and its `typed_function` theorem. `RefinedCTest/Adequacy/Function.lean` does this for the tutorial's
`add1`, and shows what else must be supplied (a physical state that realises the precondition). -/

end RefinedCTest.Guide.HandWritten
