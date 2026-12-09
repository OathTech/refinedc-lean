import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.tutorial.t04_alloc.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.spinlock.spinlock_def
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.tutorial.t04_alloc.generated_code
open RefinedCExamples.examples.spinlock.spinlock_def
namespace RefinedCExamples.tutorial.t04_alloc.generated_spec

/- Generated from [tutorial/t04_alloc.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Inlined code. -/

  def talloc_initialized : IProp GF := initialized "allocator_state" ()

  /- Definition of type [alloc_entry_t]. -/
  def alloc_entry_t_rec : ((List Nat) → RefinedType GF) → ((List Nat) → RefinedType GF) := (fun _self sizes =>
    ((maybe2_cons sizes) @@ (optionalO (fun patt__ : (Nat × _) =>
      let size := patt__.1;
      let l := patt__.2;
      ty_of_rty (&own (
        constrained (padded (struct struct_alloc_entry [
          (size @@ (int (size_t))) ,
          (_self (l))
        ]) struct_alloc_entry (Layout size 3)) iprop(
          ⌜8 ∣ (size : Int)⌝
        )
      ))
    ) null))
  )
  hint_opaque alloc_entry_t_rec : typeclass_instances

  @[li_instance] instance alloc_entry_t_rec_le : TypeMono (GF := GF) alloc_entry_t_rec := by solve_type_proper

  def alloc_entry_t : RType GF ((List Nat)) := {
    rty r__ := alloc_entry_t_rec (type_fixpoint alloc_entry_t_rec) r__
  }

  rc_omit_unused [GlobalG GF] [LockG GF] in
  theorem alloc_entry_t_unfold (sizes : (List Nat)):
    TypeEquiv (GF := GF) (sizes @@ alloc_entry_t) (
      ((maybe2_cons sizes) @@ (optionalO (fun patt__ : (Nat × _) =>
        let size := patt__.1;
        let l := patt__.2;
        ty_of_rty (&own (
          constrained (padded (struct struct_alloc_entry [
            (size @@ (int (size_t))) ,
            (l @@ alloc_entry_t)
          ]) struct_alloc_entry (Layout size 3)) iprop(
            ⌜8 ∣ (size : Int)⌝
          )
        ))
      ) null))
    )
  := by apply (type_fixpoint_unfold2 alloc_entry_t_rec sizes)

  @[reducible] def alloc_entry_t_simplify_hyp_place_inst_generated (sizes : (List Nat)) :=
    [instance simplify_hyp_place_eq _ _ (alloc_entry_t_unfold (GF := GF) sizes) with 100]
  attribute [instance 1001 - 0, li_instance] alloc_entry_t_simplify_hyp_place_inst_generated
  @[reducible] def alloc_entry_t_simplify_goal_place_inst_generated (sizes : (List Nat)) :=
    [instance simplify_goal_place_eq _ _ (alloc_entry_t_unfold (GF := GF) sizes) with 100]
  attribute [instance 1001 - 0, li_instance] alloc_entry_t_simplify_goal_place_inst_generated

  @[reducible] def alloc_entry_t_simplify_hyp_val_inst_generated (sizes : (List Nat)) :=
    [instance simplify_hyp_val_eq _ _ (alloc_entry_t_unfold (GF := GF) sizes) with 100]
  attribute [instance 1001 - 0, li_instance] alloc_entry_t_simplify_hyp_val_inst_generated
  @[reducible] def alloc_entry_t_simplify_goal_val_inst_generated (sizes : (List Nat)) :=
    [instance simplify_goal_val_eq _ _ (alloc_entry_t_unfold (GF := GF) sizes) with 100]
  attribute [instance 1001 - 0, li_instance] alloc_entry_t_simplify_goal_val_inst_generated

  /- Definition of type [alloc_state]. -/
  def alloc_state_rec : (Unit → RefinedType GF) → (Unit → RefinedType GF) := (fun _self _x__ =>
    (
      ∃ₜ (lid : lock_id),
      struct struct_alloc_state [
        (spinlock (lid)) ,
        (tylocked (lid) ("data") (ty_of_rty (alloc_entry_t)))
      ]
    )
  )
  hint_opaque alloc_state_rec : typeclass_instances

  @[li_instance] instance alloc_state_rec_le : TypeMono (GF := GF) alloc_state_rec := by solve_type_proper

  def alloc_state : RType GF (Unit) := {
    rty r__ := alloc_state_rec (type_fixpoint alloc_state_rec) r__
  }

  rc_omit_unused [GlobalG GF] in
  theorem alloc_state_unfold (_x__ : Unit):
    TypeEquiv (GF := GF) (_x__ @@ alloc_state) (
      (
        ∃ₜ (lid : lock_id),
        struct struct_alloc_state [
          (spinlock (lid)) ,
          (tylocked (lid) ("data") (ty_of_rty (alloc_entry_t)))
        ]
      )
    )
  := by apply (type_fixpoint_unfold2 alloc_state_rec _x__)

  @[reducible] def alloc_state_simplify_hyp_place_inst_generated (_x__ : Unit) :=
    [instance simplify_hyp_place_eq _ _ (alloc_state_unfold (GF := GF) _x__) with 100]
  attribute [instance 1001 - 0, li_instance] alloc_state_simplify_hyp_place_inst_generated
  @[reducible] def alloc_state_simplify_goal_place_inst_generated (_x__ : Unit) :=
    [instance simplify_goal_place_eq _ _ (alloc_state_unfold (GF := GF) _x__) with 100]
  attribute [instance 1001 - 0, li_instance] alloc_state_simplify_goal_place_inst_generated

  @[reducible] def alloc_state_simplify_hyp_val_inst_generated (_x__ : Unit) :=
    [instance simplify_hyp_val_eq _ _ (alloc_state_unfold (GF := GF) _x__) with 100]
  attribute [instance 1001 - 0, li_instance] alloc_state_simplify_hyp_val_inst_generated
  @[reducible] def alloc_state_simplify_goal_val_inst_generated (_x__ : Unit) :=
    [instance simplify_goal_val_eq _ _ (alloc_state_unfold (GF := GF) _x__) with 100]
  attribute [instance 1001 - 0, li_instance] alloc_state_simplify_goal_val_inst_generated

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Function [atomic_thread_fence] has been skipped. -/

  /- Function [atomic_signal_fence] has been skipped. -/

  /- Specifications for function [sl_init]. -/
  def type_of_sl_init : loc → FnParams GF :=
    fn(∀ p : loc; (p @@ (&own (uninit (struct_spinlock)))); True)
      → ∃ gamma : lock_id, (void); (p ◁ₗ (spinlock (gamma)))

  /- Specifications for function [sl_lock]. -/
  def type_of_sl_lock : loc × lock_id × OwnState → FnParams GF :=
    fn(∀ (p, gamma, beta) : loc × lock_id × OwnState; (p @@ (&frac{beta} (spinlock (gamma)))); True)
      → ∃ () : Unit, (void); (p ◁ₗ{beta} (spinlock (gamma))) ∗ (lock_token gamma [])

  /- Specifications for function [sl_unlock]. -/
  def type_of_sl_unlock : loc × lock_id × OwnState → FnParams GF :=
    fn(∀ (p, gamma, beta) : loc × lock_id × OwnState; (p @@ (&frac{beta} (spinlock (gamma)))); (lock_token gamma []))
      → ∃ () : Unit, (void); (p ◁ₗ{beta} (spinlock (gamma)))

  /- Specifications for function [sl_lock_both]. -/
  def type_of_sl_lock_both : loc × lock_id × OwnState × loc × lock_id × OwnState → FnParams GF :=
    fn(∀ (p2, gamma2, beta2, p1, gamma1, beta1) : loc × lock_id × OwnState × loc × lock_id × OwnState; (p2 @@ (&frac{beta2} (spinlock (gamma2)))), (p1 @@ (&frac{beta1} (spinlock (gamma1)))); True)
      → ∃ () : Unit, (void); (p2 ◁ₗ{beta2} (spinlock (gamma2))) ∗ (lock_token gamma2 []) ∗ (p1 ◁ₗ{beta1} (spinlock (gamma1))) ∗ (lock_token gamma1 [])

  /- Specifications for function [sl_lock_both_same_prov]. -/
  def type_of_sl_lock_both_same_prov : loc × lock_id × OwnState × loc × lock_id × OwnState → FnParams GF :=
    fn(∀ (p2, gamma2, beta2, p1, gamma1, beta1) : loc × lock_id × OwnState × loc × lock_id × OwnState; (p2 @@ (&frac{beta2} (spinlock (gamma2)))), (p1 @@ (&frac{beta1} (spinlock (gamma1)))); ⌜p1.1 = p2.1⌝)
      → ∃ () : Unit, (void); (p2 ◁ₗ{beta2} (spinlock (gamma2))) ∗ (lock_token gamma2 []) ∗ (p1 ◁ₗ{beta1} (spinlock (gamma1))) ∗ (lock_token gamma1 [])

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

  /- Specifications for function [init_talloc]. -/
  def type_of_init_talloc : Unit → FnParams GF :=
    fn(∀ () : Unit; (global_with_type "allocator_state" .Own (uninit struct_alloc_state)))
      → ∃ () : Unit, (void); (talloc_initialized)
end spec

hint_opaque alloc_entry_t_rec : typeclass_instances
hint_opaque alloc_entry_t : typeclass_instances
hint_opaque alloc_state_rec : typeclass_instances
hint_opaque alloc_state : typeclass_instances
end RefinedCExamples.tutorial.t04_alloc.generated_spec
