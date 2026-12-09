import RefinedC  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import ExampleProject.src.provider_context.generated_code
import ExampleProject.src.provider_context.provider_api
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open ExampleProject.src.provider_context.generated_code
open ExampleProject.src.provider_context.provider_api
namespace ExampleProject.src.provider_context.generated_spec

/- Generated from [src/provider_context.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Definition of type [buffer_box]. -/
  def buffer_box_rec : (bcView → RefinedType GF) → (bcView → RefinedType GF) := (fun _self s =>
    (
      struct struct_buffer_box [
        (ty_of_rty (&own (bcBuffer (s))))
      ]
    )
  )
  hint_opaque buffer_box_rec : typeclass_instances

  @[li_instance] instance buffer_box_rec_le : TypeMono (GF := GF) buffer_box_rec := by solve_type_proper

  def buffer_box : RType GF (bcView) := {
    rty r__ := buffer_box_rec (type_fixpoint buffer_box_rec) r__
  }

  rc_omit_unused [GlobalG GF] [MallocG GF] in
  theorem buffer_box_unfold (s : bcView):
    TypeEquiv (GF := GF) (s @@ buffer_box) (
      (
        struct struct_buffer_box [
          (ty_of_rty (&own (bcBuffer (s))))
        ]
      )
    )
  := by apply (type_fixpoint_unfold2 buffer_box_rec s)

  @[reducible] def buffer_box_simplify_hyp_place_inst_generated (s : bcView) :=
    [instance simplify_hyp_place_eq _ _ (buffer_box_unfold (GF := GF) s) with 100]
  attribute [instance 1001 - 0, li_instance] buffer_box_simplify_hyp_place_inst_generated
  @[reducible] def buffer_box_simplify_goal_place_inst_generated (s : bcView) :=
    [instance simplify_goal_place_eq _ _ (buffer_box_unfold (GF := GF) s) with 100]
  attribute [instance 1001 - 0, li_instance] buffer_box_simplify_goal_place_inst_generated

  @[reducible] def buffer_box_simplify_hyp_val_inst_generated (s : bcView) :=
    [instance simplify_hyp_val_eq _ _ (buffer_box_unfold (GF := GF) s) with 100]
  attribute [instance 1001 - 0, li_instance] buffer_box_simplify_hyp_val_inst_generated
  @[reducible] def buffer_box_simplify_goal_val_inst_generated (s : bcView) :=
    [instance simplify_goal_val_eq _ _ (buffer_box_unfold (GF := GF) s) with 100]
  attribute [instance 1001 - 0, li_instance] buffer_box_simplify_goal_val_inst_generated

  /- Specifications for function [inspect]. -/
  def type_of_inspect : bcView × loc → FnParams GF :=
    fn(∀ (s, p) : bcView × loc; (p @@ (&own (bcBuffer (s)))); True)
      → ∃ () : Unit, (void); (p ◁ₗ (bcBuffer (s)))

  /- Specifications for function [visit]. -/
  def type_of_visit : bcView × loc → FnParams GF :=
    fn(∀ (s, p) : bcView × loc; (p @@ (&own (bcBuffer (s)))); True)
      → ∃ () : Unit, (void); (p ◁ₗ (bcBuffer (s)))

  /- Specifications for function [idle]. -/
  def type_of_idle : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, ((0) @@ (int (i32))); True
end spec

hint_opaque buffer_box_rec : typeclass_instances
hint_opaque buffer_box : typeclass_instances
end ExampleProject.src.provider_context.generated_spec
