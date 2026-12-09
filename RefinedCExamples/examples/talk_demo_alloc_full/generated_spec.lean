import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.talk_demo_alloc_full.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.spinlock.spinlock_def
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.talk_demo_alloc_full.generated_code
open RefinedCExamples.examples.spinlock.spinlock_def
namespace RefinedCExamples.examples.talk_demo_alloc_full.generated_spec

/- Generated from [examples/talk_demo_alloc_full.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Inlined code. -/

  def byte_layout : Nat → layout := ly_set_size (it_layout u8)
  instance : Coe Nat layout := ⟨byte_layout⟩

  notation "Uninit" => ∃ₜ n : Nat, uninit n

  /- Definition of type [mem_t]. -/
  def mem_t_rec : (Nat → RefinedType GF) → (Nat → RefinedType GF) := (fun _self a =>
    struct struct_mem_t [
      (a @@ (int (size_t))) ,
      (ty_of_rty (&own (uninit (a))))
    ]
  )
  hint_opaque mem_t_rec : typeclass_instances

  @[li_instance] instance mem_t_rec_le : TypeMono (GF := GF) mem_t_rec := by solve_type_proper

  def mem_t : RType GF (Nat) := {
    rty r__ := mem_t_rec (type_fixpoint mem_t_rec) r__
  }

  rc_omit_unused [GlobalG GF] [LockG GF] in
  theorem mem_t_unfold (a : Nat):
    TypeEquiv (GF := GF) (a @@ mem_t) (
      struct struct_mem_t [
        (a @@ (int (size_t))) ,
        (ty_of_rty (&own (uninit (a))))
      ]
    )
  := by apply (type_fixpoint_unfold2 mem_t_rec a)

  @[reducible] def mem_t_simplify_hyp_place_inst_generated (a : Nat) :=
    [instance simplify_hyp_place_eq _ _ (mem_t_unfold (GF := GF) a) with 100]
  attribute [instance 1001 - 0, li_instance] mem_t_simplify_hyp_place_inst_generated
  @[reducible] def mem_t_simplify_goal_place_inst_generated (a : Nat) :=
    [instance simplify_goal_place_eq _ _ (mem_t_unfold (GF := GF) a) with 100]
  attribute [instance 1001 - 0, li_instance] mem_t_simplify_goal_place_inst_generated

  @[reducible] def mem_t_simplify_hyp_val_inst_generated (a : Nat) :=
    [instance simplify_hyp_val_eq _ _ (mem_t_unfold (GF := GF) a) with 100]
  attribute [instance 1001 - 0, li_instance] mem_t_simplify_hyp_val_inst_generated
  @[reducible] def mem_t_simplify_goal_val_inst_generated (a : Nat) :=
    [instance simplify_goal_val_eq _ _ (mem_t_unfold (GF := GF) a) with 100]
  attribute [instance 1001 - 0, li_instance] mem_t_simplify_goal_val_inst_generated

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

  /- Specifications for function [alloc_1]. -/
  def type_of_alloc_1 : Unit → FnParams GF :=
    fn(∀ () : Unit; (ty_of_rty (&own (ty_of_rty (mem_t)))), (ty_of_rty (int (size_t))); True)
      → ∃ () : Unit, (ty_of_rty (optionalO (fun _ : Unit =>
        ty_of_rty (&own (Uninit)) ) (null))); True

  /- Specifications for function [alloc_2]. -/
  def type_of_alloc_2 : Nat → FnParams GF :=
    fn(∀ n : Nat; (ty_of_rty (&own (ty_of_rty (mem_t)))), (n @@ (int (size_t))); True)
      → ∃ () : Unit, (ty_of_rty (optionalO (fun _ : Unit =>
        ty_of_rty (&own (uninit (n))) ) (null))); True

  /- Specifications for function [client_2]. -/
  def type_of_client_2 : Unit → FnParams GF :=
    fn(∀ () : Unit; (ty_of_rty (&own (ty_of_rty (mem_t)))); True)
      → ∃ () : Unit, (void); True

  /- Specifications for function [alloc_2_alt]. -/
  def type_of_alloc_2_alt : loc → FnParams GF :=
    fn(∀ p : loc; (p @@ (&own (ty_of_rty (mem_t)))), (ty_of_rty (int (size_t))); True)
      → ∃ () : Unit, (ty_of_rty (optionalO (fun _ : Unit =>
        ty_of_rty (&own (Uninit)) ) (null))); (p ◁ₗ (ty_of_rty (mem_t)))

  /- Specifications for function [alloc_3]. -/
  def type_of_alloc_3 : loc × Nat → FnParams GF :=
    fn(∀ (p, n) : loc × Nat; (p @@ (&own (ty_of_rty (mem_t)))), (n @@ (int (size_t))); True)
      → ∃ () : Unit, (ty_of_rty (optionalO (fun _ : Unit =>
        ty_of_rty (&own (uninit (n)))
      ) (null))); (p ◁ₗ (ty_of_rty (mem_t)))

  /- Specifications for function [alloc_full]. -/
  def type_of_alloc_full : Nat × Nat × loc → FnParams GF :=
    fn(∀ (a, n, p) : Nat × Nat × loc; (p @@ (&own (a @@ (mem_t)))), (n @@ (int (size_t))); True)
      → ∃ () : Unit, ((n ≤ a) @@ (optional (ty_of_rty (&own (uninit (n)))) (null))); (p ◁ₗ ((bif decide (n ≤ a) then a - n else a) @@ (mem_t)))

  /- Specifications for function [client_full]. -/
  def type_of_client_full : Unit → FnParams GF :=
    fn(∀ () : Unit; (ty_of_rty (&own (ty_of_rty (mem_t)))); True)
      → ∃ () : Unit, (void); True

  /- Specifications for function [alloc_from_start]. -/
  def type_of_alloc_from_start : Nat × Nat × loc → FnParams GF :=
    fn(∀ (a, n, p) : Nat × Nat × loc; (p @@ (&own (a @@ (mem_t)))), (n @@ (int (size_t))); True)
      → ∃ () : Unit, ((n ≤ a) @@ (optional (ty_of_rty (&own (uninit (n)))) (null))); (p ◁ₗ ((bif decide (n ≤ a) then a - n else a) @@ (mem_t)))
end spec

hint_opaque mem_t_rec : typeclass_instances
hint_opaque mem_t : typeclass_instances
end RefinedCExamples.examples.talk_demo_alloc_full.generated_spec
