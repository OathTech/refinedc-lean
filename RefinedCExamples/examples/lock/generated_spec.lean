import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.lock.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.spinlock.spinlock_def
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.lock.generated_code
open RefinedCExamples.examples.spinlock.spinlock_def
namespace RefinedCExamples.examples.lock.generated_spec

/- Generated from [examples/lock.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Definition of type [lock_test]. -/
  def lock_test_rec : (Int × Int × Int → RefinedType GF) → (Int × Int × Int → RefinedType GF) := (fun _self patt__ =>
    let n1 := patt__.1;
    let n2 := patt__.2.1;
    let n3 := patt__.2.2;
    ∃ₜ (l : lock_id),
    struct struct_lock_test [
      (n1 @@ (int (size_t))) ,
      (spinlock (l)) ,
      (tylocked_ex (l) ("locked_int") (n2) (fun n =>
        n @@ (int (size_t))
      )) ,
      ((tylocked_ex (l) ("locked_struct") (n3) (fun n3 =>
        ∃ₜ (a : Int) (b : Int),
        constrained (struct struct_lock_test_inner [
          (a @@ (int (size_t))) ,
          (b @@ (int (size_t)))
        ]) iprop(
          ⌜n3 = a + b⌝ ∗
          ⌜n3 ∈ size_t⌝
        )
      )))
    ]
  )
  hint_opaque lock_test_rec : typeclass_instances

  @[li_instance] instance lock_test_rec_le : TypeMono (GF := GF) lock_test_rec := by solve_type_proper

  def lock_test : RType GF (Int × Int × Int) := {
    rty r__ := lock_test_rec (type_fixpoint lock_test_rec) r__
  }

  rc_omit_unused [GlobalG GF] in
  theorem lock_test_unfold (patt__ : Int × Int × Int):
    TypeEquiv (GF := GF) (patt__ @@ lock_test) (
      let n1 := patt__.1;
      let n2 := patt__.2.1;
      let n3 := patt__.2.2;
      ∃ₜ (l : lock_id),
      struct struct_lock_test [
        (n1 @@ (int (size_t))) ,
        (spinlock (l)) ,
        (tylocked_ex (l) ("locked_int") (n2) (fun n =>
          n @@ (int (size_t))
        )) ,
        ((tylocked_ex (l) ("locked_struct") (n3) (fun n3 =>
          ∃ₜ (a : Int) (b : Int),
          constrained (struct struct_lock_test_inner [
            (a @@ (int (size_t))) ,
            (b @@ (int (size_t)))
          ]) iprop(
            ⌜n3 = a + b⌝ ∗
            ⌜n3 ∈ size_t⌝
          )
        )))
      ]
    )
  := by apply (type_fixpoint_unfold2 lock_test_rec patt__)

  @[reducible] def lock_test_simplify_hyp_place_inst_generated (patt__ : Int × Int × Int) :=
    [instance simplify_hyp_place_eq _ _ (lock_test_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] lock_test_simplify_hyp_place_inst_generated
  @[reducible] def lock_test_simplify_goal_place_inst_generated (patt__ : Int × Int × Int) :=
    [instance simplify_goal_place_eq _ _ (lock_test_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] lock_test_simplify_goal_place_inst_generated

  @[reducible] def lock_test_simplify_hyp_val_inst_generated (patt__ : Int × Int × Int) :=
    [instance simplify_hyp_val_eq _ _ (lock_test_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] lock_test_simplify_hyp_val_inst_generated
  @[reducible] def lock_test_simplify_goal_val_inst_generated (patt__ : Int × Int × Int) :=
    [instance simplify_goal_val_eq _ _ (lock_test_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] lock_test_simplify_goal_val_inst_generated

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

  /- Specifications for function [init]. -/
  def type_of_init : loc → FnParams GF :=
    fn(∀ p : loc; (p @@ (&own (uninit (struct_lock_test)))); True)
      → ∃ () : Unit, (void); (p ◁ₗ (((0, 0, 10)) @@ (lock_test)))

  /- Specifications for function [write_outside]. -/
  def type_of_write_outside : loc × Int × Int × Int × Int → FnParams GF :=
    fn(∀ (p, n, n1, n2, n3) : loc × Int × Int × Int × Int; (p @@ (&own (((n1, n2, n3)) @@ (lock_test)))), (n @@ (int (size_t))); True)
      → ∃ () : Unit, (void); (p ◁ₗ (((n, n2, n3)) @@ (lock_test)))

  /- Specifications for function [read_outside]. -/
  def type_of_read_outside : loc × Int × Int × Int → FnParams GF :=
    fn(∀ (p, n1, n2, n3) : loc × Int × Int × Int; (p @@ (&own (((n1, n2, n3)) @@ (lock_test)))); True)
      → ∃ () : Unit, (n1 @@ (int (size_t))); (p ◁ₗ (((n1, n2, n3)) @@ (lock_test)))

  /- Specifications for function [write_locked]. -/
  def type_of_write_locked : loc × Int × OwnState × Int × Int × Int → FnParams GF :=
    fn(∀ (p, n, q, n1, n2, n3) : loc × Int × OwnState × Int × Int × Int; (p @@ (&frac{q} (((n1, n2, n3)) @@ (lock_test)))), (n @@ (int (size_t))); True)
      → ∃ () : Unit, (void); (p ◁ₗ{q} (((n1, n, n3)) @@ (lock_test)))

  /- Specifications for function [read_locked]. -/
  def type_of_read_locked : loc × OwnState × Int × Int × Int → FnParams GF :=
    fn(∀ (p, q, n1, n2, n3) : loc × OwnState × Int × Int × Int; (p @@ (&frac{q} (((n1, n2, n3)) @@ (lock_test)))); True)
      → ∃ n : Int, (n @@ (int (size_t))); (p ◁ₗ{q} (((n1, n2, n3)) @@ (lock_test))) ∗ ⌜q = .Own → n = n2⌝

  /- Specifications for function [increment]. -/
  def type_of_increment : loc × OwnState × Int × Int × Int → FnParams GF :=
    fn(∀ (p, q, n1, n2, n3) : loc × OwnState × Int × Int × Int; (p @@ (&frac{q} (((n1, n2, n3)) @@ (lock_test)))); True)
      → ∃ n : Int, (n @@ (int (size_t))); (p ◁ₗ{q} (((n1, n2, n3)) @@ (lock_test))) ∗ ⌜q = .Own → n ≤ n3⌝
end spec

hint_opaque lock_test_rec : typeclass_instances
hint_opaque lock_test : typeclass_instances
end RefinedCExamples.examples.lock.generated_spec
