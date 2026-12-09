import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.paper_example_2_1.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.spinlock.spinlock_def
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.paper_example_2_1.generated_code
open RefinedCExamples.examples.spinlock.spinlock_def
namespace RefinedCExamples.examples.paper_example_2_1.generated_spec

/- Generated from [examples/paper_example_2_1.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Inlined code. -/

  def byte_layout : Nat → layout := ly_set_size (it_layout u8)
  instance : Coe Nat layout := ⟨byte_layout⟩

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

  /- Specifications for function [alloc]. -/
  def type_of_alloc : Nat × Nat × loc → FnParams GF :=
    fn(∀ (a, n, p) : Nat × Nat × loc; (p @@ (&own (a @@ (mem_t)))), (n @@ (int (size_t))); True)
      → ∃ () : Unit, ((n ≤ a) @@ (optional (ty_of_rty (&own (uninit (n)))) (null))); (p ◁ₗ ((bif decide (n ≤ a) then a - n else a) @@ (mem_t)))

  /- Specifications for function [alloc_from_start]. -/
  def type_of_alloc_from_start : Nat × Nat × loc → FnParams GF :=
    fn(∀ (a, n, p) : Nat × Nat × loc; (p @@ (&own (a @@ (mem_t)))), (n @@ (int (size_t))); True)
      → ∃ () : Unit, ((n ≤ a) @@ (optional (ty_of_rty (&own (uninit (n)))) (null))); (p ◁ₗ ((bif decide (n ≤ a) then a - n else a) @@ (mem_t)))

  /- Specifications for function [thread_safe_alloc]. -/
  def type_of_thread_safe_alloc : lock_id × Nat → FnParams GF :=
    fn(∀ (lid, n) : lock_id × Nat; (n @@ (int (size_t))); (initialized "lock" lid) ∗ (initialized "data" lid))
      → ∃ () : Unit, (ty_of_rty (optionalO (fun _ : Unit =>
        ty_of_rty (&own (uninit (n))) ) (null))); True

  /- Specifications for function [fork]. -/
  def type_of_fork : (RefinedType GF) × (IProp GF) → FnParams GF :=
    fn(∀ (ty, P) : (RefinedType GF) × (IProp GF); (ty_of_rty (function_ptr (fn(∀ () : Unit; &own ty; P) → ∃ () : Unit, void; True))), (ty_of_rty (&own (ty))); (P))
      → ∃ () : Unit, (void); True

  /- Specifications for function [test_thread_safe_alloc_fork_fn]. -/
  def type_of_test_thread_safe_alloc_fork_fn : Unit → FnParams GF :=
    fn(∀ () : Unit; (ty_of_rty (&own (∃ₜ n : Nat, n @@ (int (size_t))))); (iprop(∃ lid : GName, initialized "lock" lid ∗ initialized "data" lid)))
      → ∃ () : Unit, (void); True

  /- Specifications for function [test_thread_safe_alloc]. -/
  def type_of_test_thread_safe_alloc : GName → FnParams GF :=
    fn(∀ lid : GName; (initialized "lock" lid) ∗ (initialized "data" lid) ∗ (global_with_type "param" .Own (uninit size_t)))
      → ∃ () : Unit, (void); True
end spec

hint_opaque mem_t_rec : typeclass_instances
hint_opaque mem_t : typeclass_instances
end RefinedCExamples.examples.paper_example_2_1.generated_spec
