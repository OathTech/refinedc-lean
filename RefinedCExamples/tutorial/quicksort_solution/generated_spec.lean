import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.tutorial.quicksort_solution.generated_code
import RefinedCExamples.tutorial.quicksort_solution.list_proofs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.tutorial.quicksort_solution.generated_code
open RefinedCExamples.tutorial.quicksort_solution.list_proofs
namespace RefinedCExamples.tutorial.quicksort_solution.generated_spec

/- Generated from [tutorial/quicksort_solution.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Definition of type [list_t]. -/
  def list_t_rec : ((List Int) → RefinedType GF) → ((List Int) → RefinedType GF) := (fun _self xs =>
    ((xs ≠ []) @@ (optional (ty_of_rty (&own (
      ∃ₜ (y : Int) (ys : List Int),
      constrained (struct struct_list_node [
        (y @@ (int (i32))) ,
        (_self (ys))
      ]) iprop(
        ⌜xs = y :: ys⌝
      )
    ))) (null)))
  )
  hint_opaque list_t_rec : typeclass_instances

  @[li_instance] instance list_t_rec_le : TypeMono (GF := GF) list_t_rec := by solve_type_proper

  def list_t : RType GF ((List Int)) := {
    rty r__ := list_t_rec (type_fixpoint list_t_rec) r__
  }

  rc_omit_unused [GlobalG GF] in
  theorem list_t_unfold (xs : (List Int)):
    TypeEquiv (GF := GF) (xs @@ list_t) (
      ((xs ≠ []) @@ (optional (ty_of_rty (&own (
        ∃ₜ (y : Int) (ys : List Int),
        constrained (struct struct_list_node [
          (y @@ (int (i32))) ,
          (ys @@ list_t)
        ]) iprop(
          ⌜xs = y :: ys⌝
        )
      ))) (null)))
    )
  := by apply (type_fixpoint_unfold2 list_t_rec xs)

  @[reducible] def list_t_simplify_hyp_place_inst_generated (xs : (List Int)) :=
    [instance simplify_hyp_place_eq _ _ (list_t_unfold (GF := GF) xs) with 100]
  attribute [instance 1001 - 0, li_instance] list_t_simplify_hyp_place_inst_generated
  @[reducible] def list_t_simplify_goal_place_inst_generated (xs : (List Int)) :=
    [instance simplify_goal_place_eq _ _ (list_t_unfold (GF := GF) xs) with 100]
  attribute [instance 1001 - 0, li_instance] list_t_simplify_goal_place_inst_generated

  @[reducible] def list_t_simplify_hyp_val_inst_generated (xs : (List Int)) :=
    [instance simplify_hyp_val_eq _ _ (list_t_unfold (GF := GF) xs) with 100]
  attribute [instance 1001 - 0, li_instance] list_t_simplify_hyp_val_inst_generated
  @[reducible] def list_t_simplify_goal_val_inst_generated (xs : (List Int)) :=
    [instance simplify_goal_val_eq _ _ (list_t_unfold (GF := GF) xs) with 100]
  attribute [instance 1001 - 0, li_instance] list_t_simplify_goal_val_inst_generated

  /- Specifications for function [append]. -/
  def type_of_append : loc × (List Int) × (List Int) → FnParams GF :=
    fn(∀ (p, xs, ys) : loc × (List Int) × (List Int); (p @@ (&own (xs @@ (list_t)))), (ys @@ (list_t)); True)
      → ∃ () : Unit, (void); (p ◁ₗ ((xs ++ ys) @@ (list_t)))

  /- Specifications for function [partition]. -/
  def type_of_partition : loc × (List Int) × Int → FnParams GF :=
    fn(∀ (p, xs, z) : loc × (List Int) × Int; (p @@ (&own (xs @@ (list_t)))), (z @@ (int (i32))); True)
      → ∃ () : Unit, ((xs.filter (fun v => decide (z ≤ v))) @@ (list_t)); (p ◁ₗ ((xs.filter (fun v => decide (v < z))) @@ (list_t)))

  /- Specifications for function [quicksort]. -/
  def type_of_quicksort : (List Int) × loc → FnParams GF :=
    fn(∀ (list_l, l) : (List Int) × loc; (l @@ (&own (list_l @@ (list_t)))); True)
      → ∃ sorted_l : (List Int), (void); (l ◁ₗ (sorted_l @@ (list_t))) ∗ ⌜List.Perm list_l sorted_l⌝ ∗ ⌜Sorted (· ≤ ·) sorted_l⌝
end spec

hint_opaque list_t_rec : typeclass_instances
hint_opaque list_t : typeclass_instances
end RefinedCExamples.tutorial.quicksort_solution.generated_spec
