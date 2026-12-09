import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.mpool_simpl.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.mpool_simpl.generated_code
namespace RefinedCExamples.examples.mpool_simpl.generated_spec

/- Generated from [examples/mpool_simpl.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Inlined code. -/

  def ENTRY_LAYOUT : layout := { ly_size := 16, ly_align_log := 3 }

  /- Definition of type [mpool_entry]. -/
  def mpool_entry_rec : (Nat → RefinedType GF) → (Nat → RefinedType GF) := (fun _self n =>
    padded (struct struct_mpool_entry [
      ((0 < n) @@ (optional (ty_of_rty (&own (_self ((n - 1))))) null))
    ]) struct_mpool_entry ENTRY_LAYOUT
  )
  hint_opaque mpool_entry_rec : typeclass_instances

  @[li_instance] instance mpool_entry_rec_le : TypeMono (GF := GF) mpool_entry_rec := by solve_type_proper

  def mpool_entry : RType GF (Nat) := {
    rty r__ := mpool_entry_rec (type_fixpoint mpool_entry_rec) r__
  }

  rc_omit_unused [GlobalG GF] in
  theorem mpool_entry_unfold (n : Nat):
    TypeEquiv (GF := GF) (n @@ mpool_entry) (
      padded (struct struct_mpool_entry [
        ((0 < n) @@ (optional (ty_of_rty (&own ((n - 1) @@ mpool_entry))) null))
      ]) struct_mpool_entry ENTRY_LAYOUT
    )
  := by apply (type_fixpoint_unfold2 mpool_entry_rec n)

  @[reducible] def mpool_entry_simplify_hyp_place_inst_generated (n : Nat) :=
    [instance simplify_hyp_place_eq _ _ (mpool_entry_unfold (GF := GF) n) with 100]
  attribute [instance 1001 - 0, li_instance] mpool_entry_simplify_hyp_place_inst_generated
  @[reducible] def mpool_entry_simplify_goal_place_inst_generated (n : Nat) :=
    [instance simplify_goal_place_eq _ _ (mpool_entry_unfold (GF := GF) n) with 100]
  attribute [instance 1001 - 0, li_instance] mpool_entry_simplify_goal_place_inst_generated

  @[reducible] def mpool_entry_simplify_hyp_val_inst_generated (n : Nat) :=
    [instance simplify_hyp_val_eq _ _ (mpool_entry_unfold (GF := GF) n) with 100]
  attribute [instance 1001 - 0, li_instance] mpool_entry_simplify_hyp_val_inst_generated
  @[reducible] def mpool_entry_simplify_goal_val_inst_generated (n : Nat) :=
    [instance simplify_goal_val_eq _ _ (mpool_entry_unfold (GF := GF) n) with 100]
  attribute [instance 1001 - 0, li_instance] mpool_entry_simplify_goal_val_inst_generated

  /- Definition of type [mpool]. -/
  def mpool_rec : (Nat → RefinedType GF) → (Nat → RefinedType GF) := (fun _self n =>
    struct struct_mpool [
      ((0 < n) @@ (optional (ty_of_rty (&own ((n - 1) @@ (mpool_entry)))) null))
    ]
  )
  hint_opaque mpool_rec : typeclass_instances

  @[li_instance] instance mpool_rec_le : TypeMono (GF := GF) mpool_rec := by solve_type_proper

  def mpool : RType GF (Nat) := {
    rty r__ := mpool_rec (type_fixpoint mpool_rec) r__
  }

  rc_omit_unused [GlobalG GF] in
  theorem mpool_unfold (n : Nat):
    TypeEquiv (GF := GF) (n @@ mpool) (
      struct struct_mpool [
        ((0 < n) @@ (optional (ty_of_rty (&own ((n - 1) @@ (mpool_entry)))) null))
      ]
    )
  := by apply (type_fixpoint_unfold2 mpool_rec n)

  @[reducible] def mpool_simplify_hyp_place_inst_generated (n : Nat) :=
    [instance simplify_hyp_place_eq _ _ (mpool_unfold (GF := GF) n) with 100]
  attribute [instance 1001 - 0, li_instance] mpool_simplify_hyp_place_inst_generated
  @[reducible] def mpool_simplify_goal_place_inst_generated (n : Nat) :=
    [instance simplify_goal_place_eq _ _ (mpool_unfold (GF := GF) n) with 100]
  attribute [instance 1001 - 0, li_instance] mpool_simplify_goal_place_inst_generated

  @[reducible] def mpool_simplify_hyp_val_inst_generated (n : Nat) :=
    [instance simplify_hyp_val_eq _ _ (mpool_unfold (GF := GF) n) with 100]
  attribute [instance 1001 - 0, li_instance] mpool_simplify_hyp_val_inst_generated
  @[reducible] def mpool_simplify_goal_val_inst_generated (n : Nat) :=
    [instance simplify_goal_val_eq _ _ (mpool_unfold (GF := GF) n) with 100]
  attribute [instance 1001 - 0, li_instance] mpool_simplify_goal_val_inst_generated

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [mpool_init]. -/
  def type_of_mpool_init : loc → FnParams GF :=
    fn(∀ p : loc; (p @@ (&own (uninit (struct_mpool)))); True)
      → ∃ () : Unit, (void); (p ◁ₗ ((0) @@ (mpool)))

  /- Specifications for function [mpool_get]. -/
  def type_of_mpool_get : loc × Nat → FnParams GF :=
    fn(∀ (p, n) : loc × Nat; (p @@ (&own (n @@ (mpool)))); True)
      → ∃ () : Unit, ((0 < n) @@ (optional (ty_of_rty (&own (uninit (ENTRY_LAYOUT)))) null)); (p ◁ₗ ((n - 1) @@ (mpool)))

  /- Specifications for function [mpool_put]. -/
  def type_of_mpool_put : loc × Nat → FnParams GF :=
    fn(∀ (p, n) : loc × Nat; (p @@ (&own (n @@ (mpool)))), (ty_of_rty (&own (uninit (ENTRY_LAYOUT)))); True)
      → ∃ () : Unit, (void); (p ◁ₗ ((n + 1) @@ (mpool)))

  /- Specifications for function [main]. -/
  def type_of_main : Unit → FnParams GF :=
    fn(∀ () : Unit; (global_with_type "e1" OwnState.Own (uninit (ENTRY_LAYOUT))) ∗ (global_with_type "e2" OwnState.Own (uninit (ENTRY_LAYOUT))))
      → ∃ () : Unit, (ty_of_rty (int (i32))); True
end spec

hint_opaque mpool_entry_rec : typeclass_instances
hint_opaque mpool_entry : typeclass_instances
hint_opaque mpool_rec : typeclass_instances
hint_opaque mpool : typeclass_instances
end RefinedCExamples.examples.mpool_simpl.generated_spec
