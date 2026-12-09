import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.latch.generated_code
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.latch.generated_code
namespace RefinedCExamples.examples.latch.generated_spec

/- Generated from [examples/latch.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Definition of type [latch]. -/
  def latch_rec : ((IProp GF) → RefinedType GF) → ((IProp GF) → RefinedType GF) := (fun _self P =>
    struct struct_latch [
      (atomic_bool (u8) (iprop(□ P)) (iprop(True)))
    ]
  )
  hint_opaque latch_rec : typeclass_instances

  @[li_instance] instance latch_rec_le : TypeMono (GF := GF) latch_rec := by solve_type_proper

  -- upstream's name repeats its module's namespace component; iris-lean's dupNamespace linter is off for this declaration only
  set_option linter.iris.dupNamespace false in
  def latch : RType GF ((IProp GF)) := {
    rty r__ := latch_rec (type_fixpoint latch_rec) r__
  }

  rc_omit_unused [GlobalG GF] in
  theorem latch_unfold (P : (IProp GF)):
    TypeEquiv (GF := GF) (P @@ latch) (
      struct struct_latch [
        (atomic_bool (u8) (iprop(□ P)) (iprop(True)))
      ]
    )
  := by apply (type_fixpoint_unfold2 latch_rec P)

  @[reducible] def latch_simplify_hyp_place_inst_generated (P : (IProp GF)) :=
    [instance simplify_hyp_place_eq _ _ (latch_unfold (GF := GF) P) with 100]
  attribute [instance 1001 - 0, li_instance] latch_simplify_hyp_place_inst_generated
  @[reducible] def latch_simplify_goal_place_inst_generated (P : (IProp GF)) :=
    [instance simplify_goal_place_eq _ _ (latch_unfold (GF := GF) P) with 100]
  attribute [instance 1001 - 0, li_instance] latch_simplify_goal_place_inst_generated

  @[reducible] def latch_simplify_hyp_val_inst_generated (P : (IProp GF)) :=
    [instance simplify_hyp_val_eq _ _ (latch_unfold (GF := GF) P) with 100]
  attribute [instance 1001 - 0, li_instance] latch_simplify_hyp_val_inst_generated
  @[reducible] def latch_simplify_goal_val_inst_generated (P : (IProp GF)) :=
    [instance simplify_goal_val_eq _ _ (latch_unfold (GF := GF) P) with 100]
  attribute [instance 1001 - 0, li_instance] latch_simplify_goal_val_inst_generated

  /- Function [atomic_thread_fence] has been skipped. -/

  /- Function [atomic_signal_fence] has been skipped. -/

  /- Specifications for function [latch_wait]. -/
  def type_of_latch_wait : loc × OwnState × (IProp GF) → FnParams GF :=
    fn(∀ (p, beta, P) : loc × OwnState × (IProp GF); (p @@ (&frac{beta} (P @@ (latch)))); True)
      → ∃ () : Unit, (void); (p ◁ₗ{beta} (P @@ (latch))) ∗ (P)

  /- Specifications for function [latch_release]. -/
  def type_of_latch_release : loc × OwnState × (IProp GF) → FnParams GF :=
    fn(∀ (p, beta, P) : loc × OwnState × (IProp GF); (p @@ (&frac{beta} (P @@ (latch)))); (iprop(□ P)))
      → ∃ () : Unit, (void); (p ◁ₗ{beta} (P @@ (latch)))
end spec

hint_opaque latch_rec : typeclass_instances
hint_opaque latch : typeclass_instances
end RefinedCExamples.examples.latch.generated_spec
