import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.paper_example_2_2.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.spinlock.spinlock_def
import RefinedC.Lithium.Multiset
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.paper_example_2_2.generated_code
open RefinedCExamples.examples.spinlock.spinlock_def RefinedC.Lithium.Multiset
namespace RefinedCExamples.examples.paper_example_2_2.generated_spec

/- Generated from [examples/paper_example_2_2.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Inlined code. -/

  def layout_of_nat : Nat → layout := ly_set_size (layout_of struct_chunk)
  instance : Coe Nat layout := ⟨layout_of_nat⟩

  /- Definition of type [chunks_t]. -/
  def chunks_t_rec : ((gmultiset Nat) → RefinedType GF) → ((gmultiset Nat) → RefinedType GF) := (fun _self s =>
    ((s ≠ ∅) @@ (optional (ty_of_rty (&own (
      ∃ₜ (n : Nat) (tail : gmultiset Nat),
      constrained (padded (struct struct_chunk [
        (n @@ (int (size_t))) ,
        (_self (tail))
      ]) struct_chunk n) iprop(
        ⌜s = {n} + tail⌝ ∗
        ⌜∀ k, k ∈ tail → n ≤ k⌝
      )
    ))) (null)))
  )
  hint_opaque chunks_t_rec : typeclass_instances

  @[li_instance] instance chunks_t_rec_le : TypeMono (GF := GF) chunks_t_rec := by solve_type_proper

  def chunks_t : RType GF ((gmultiset Nat)) := {
    rty r__ := chunks_t_rec (type_fixpoint chunks_t_rec) r__
  }

  rc_omit_unused [GlobalG GF] [LockG GF] in
  theorem chunks_t_unfold (s : (gmultiset Nat)):
    TypeEquiv (GF := GF) (s @@ chunks_t) (
      ((s ≠ ∅) @@ (optional (ty_of_rty (&own (
        ∃ₜ (n : Nat) (tail : gmultiset Nat),
        constrained (padded (struct struct_chunk [
          (n @@ (int (size_t))) ,
          (tail @@ chunks_t)
        ]) struct_chunk n) iprop(
          ⌜s = {n} + tail⌝ ∗
          ⌜∀ k, k ∈ tail → n ≤ k⌝
        )
      ))) (null)))
    )
  := by apply (type_fixpoint_unfold2 chunks_t_rec s)

  @[reducible] def chunks_t_simplify_hyp_place_inst_generated (s : (gmultiset Nat)) :=
    [instance simplify_hyp_place_eq _ _ (chunks_t_unfold (GF := GF) s) with 100]
  attribute [instance 1001 - 0, li_instance] chunks_t_simplify_hyp_place_inst_generated
  @[reducible] def chunks_t_simplify_goal_place_inst_generated (s : (gmultiset Nat)) :=
    [instance simplify_goal_place_eq _ _ (chunks_t_unfold (GF := GF) s) with 100]
  attribute [instance 1001 - 0, li_instance] chunks_t_simplify_goal_place_inst_generated

  @[reducible] def chunks_t_simplify_hyp_val_inst_generated (s : (gmultiset Nat)) :=
    [instance simplify_hyp_val_eq _ _ (chunks_t_unfold (GF := GF) s) with 100]
  attribute [instance 1001 - 0, li_instance] chunks_t_simplify_hyp_val_inst_generated
  @[reducible] def chunks_t_simplify_goal_val_inst_generated (s : (gmultiset Nat)) :=
    [instance simplify_goal_val_eq _ _ (chunks_t_unfold (GF := GF) s) with 100]
  attribute [instance 1001 - 0, li_instance] chunks_t_simplify_goal_val_inst_generated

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

  /- Specifications for function [free]. -/
  def type_of_free : (gmultiset Nat) × loc × Nat → FnParams GF :=
    fn(∀ (s, p, n) : (gmultiset Nat) × loc × Nat; (p @@ (&own (s @@ (chunks_t)))), (ty_of_rty (&own (uninit (n)))), (n @@ (int (size_t))); ⌜sizeof (layout_of struct_chunk) ≤ n⌝)
      → ∃ () : Unit, (void); (p ◁ₗ (({n} + s) @@ (chunks_t)))
end spec

hint_opaque chunks_t_rec : typeclass_instances
hint_opaque chunks_t : typeclass_instances
end RefinedCExamples.examples.paper_example_2_2.generated_spec
