import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.talk_demo3.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.Typing.Malloc
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.talk_demo3.generated_code
namespace RefinedCExamples.examples.talk_demo3.generated_spec

/- Generated from [examples/talk_demo3.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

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

  rc_omit_unused [GlobalG GF] [MallocG GF] in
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

  /- Specifications for function [safe_exit]. -/
  def type_of_safe_exit : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, (void); ⌜False⌝

  /- Specifications for function [malloc]. -/
  def type_of_malloc : Int → FnParams GF :=
    fn(∀ n : Int; (n @@ (int (size_t))); True)
      → ∃ () : Unit, (ty_of_rty (optionalO (fun _ : Unit =>
        ty_of_rty (&own (malloced (n) (uninit (ly_max_align n.toNat))))
      ) (null))); True

  /- Specifications for function [free]. -/
  def type_of_free : Int → FnParams GF :=
    fn(∀ n : Int; (ty_of_rty (&own (malloced_early (n) (uninit (ly_max_align n.toNat))))); True)
      → ∃ () : Unit, (void); True

  /- Specifications for function [xmalloc]. -/
  def type_of_xmalloc : Int → FnParams GF :=
    fn(∀ n : Int; (n @@ (int (size_t))); True)
      → ∃ () : Unit, (ty_of_rty (&own (malloced (n) (uninit (ly_max_align n.toNat))))); True

  /- Specifications for function [append]. -/
  def type_of_append : loc → FnParams GF :=
    fn(∀ p : loc; (p @@ (&own (ty_of_rty (list_t)))), (ty_of_rty (list_t)); True)
      → ∃ () : Unit, (void); (p ◁ₗ (ty_of_rty (list_t)))

  /- Function [test] has been skipped. -/
end spec

hint_opaque list_t_rec : typeclass_instances
hint_opaque list_t : typeclass_instances
end RefinedCExamples.examples.talk_demo3.generated_spec
