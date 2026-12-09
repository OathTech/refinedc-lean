import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.tutorial.VerifyThis.t03_ownership_and_refinements.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.tutorial.VerifyThis.t03_ownership_and_refinements.generated_code
namespace RefinedCExamples.tutorial.VerifyThis.t03_ownership_and_refinements.generated_spec

/- Generated from [tutorial/VerifyThis/t03_ownership_and_refinements.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Inlined code. -/

  def talloc_initialized : IProp GF := initialized "allocator_state" ()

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

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [talloc]. -/
  def type_of_talloc : Nat → FnParams GF :=
    fn(∀ size : Nat; (size @@ (int (size_t))); ⌜size + 16 ≤ max_int size_t⌝ ∗ ⌜8 ∣ (size : Int)⌝ ∗ (talloc_initialized))
      → ∃ () : Unit, (ty_of_rty (&own (uninit (Layout size 3)))); True

  /- Specifications for function [tfree]. -/
  def type_of_tfree : Nat → FnParams GF :=
    fn(∀ size : Nat; (size @@ (int (size_t))), (ty_of_rty (&own (uninit (Layout size 3)))); (talloc_initialized) ∗ ⌜8 ∣ (size : Int)⌝)
      → ∃ () : Unit, (void); True

  /- Specifications for function [talloc_array]. -/
  def type_of_talloc_array : Nat × Nat → FnParams GF :=
    fn(∀ (size, n) : Nat × Nat; (size @@ (int (size_t))), (n @@ (int (size_t))); ⌜size * n + 16 ≤ max_int size_t⌝ ∗ ⌜8 ∣ (size : Int)⌝ ∗ (talloc_initialized))
      → ∃ () : Unit, (ty_of_rty (&own (array (Layout size 3) (List.replicate n (uninit (Layout size 3)))))); True

  /- Specifications for function [tfree_array]. -/
  def type_of_tfree_array : Nat × Nat → FnParams GF :=
    fn(∀ (size, n) : Nat × Nat; (size @@ (int (size_t))), (n @@ (int (size_t))), (ty_of_rty (&own (array (Layout size 3) (List.replicate n (uninit (Layout size 3)))))); ⌜size * n ≤ max_int size_t⌝ ∗ ⌜8 ∣ (size : Int)⌝ ∗ (talloc_initialized))
      → ∃ () : Unit, (void); True

  /- Specifications for function [append]. -/
  def type_of_append : loc × (List Int) × (List Int) → FnParams GF :=
    fn(∀ (p, xs, ys) : loc × (List Int) × (List Int); (p @@ (&own (xs @@ (list_t)))), (ys @@ (list_t)); True)
      → ∃ () : Unit, (void); (p ◁ₗ ((xs ++ ys) @@ (list_t)))

  /- Specifications for function [test]. -/
  def type_of_test : Unit → FnParams GF :=
    fn(∀ () : Unit; (talloc_initialized)) → ∃ () : Unit, (void); True
end spec

hint_opaque list_t_rec : typeclass_instances
hint_opaque list_t : typeclass_instances
end RefinedCExamples.tutorial.VerifyThis.t03_ownership_and_refinements.generated_spec
