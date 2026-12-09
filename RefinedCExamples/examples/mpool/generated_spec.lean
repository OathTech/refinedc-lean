import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.mpool.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.spinlock.spinlock_def
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.mpool.generated_code
open RefinedCExamples.examples.spinlock.spinlock_def
namespace RefinedCExamples.examples.mpool.generated_spec

/- Generated from [examples/mpool.c]. -/
/- The source is under the Apache License 2.0 (Copyright 2018 The Hafnium Authors): see RefinedCExamples/examples/LICENSE.md and docs/licenses/Apache-2.0.txt. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Definition of type [mpool_chunk_t]. -/
  def mpool_chunk_t_rec : (Nat × Nat → RefinedType GF) → (Nat × Nat → RefinedType GF) := (fun _self patt__ =>
    let len := patt__.1;
    let entry_size := patt__.2;
    ((0 < len) @@ (optional (ty_of_rty (&own (
      ∃ₜ (size : Int) (next : Nat) (ly : layout),
      let «local» : Nat := Int.toNat (Z.quot size entry_size);
      constrained (padded (struct struct_mpool_chunk [
        (size @@ (int (size_t))) ,
        (_self (next, (entry_size)))
      ]) struct_mpool_chunk ly) iprop(
        ⌜(entry_size : Int) ∣ size⌝ ∗
        ⌜len = «local» + next⌝ ∗
        ⌜«local» > 0⌝ ∗
        ⌜ly = ly_with_align (Int.toNat size) entry_size⌝
      )
    ))) null))
  )
  hint_opaque mpool_chunk_t_rec : typeclass_instances

  @[li_instance] instance mpool_chunk_t_rec_le : TypeMono (GF := GF) mpool_chunk_t_rec := by solve_type_proper

  def mpool_chunk_t (entry_size : Nat) : RType GF (Nat) := {
    rty r__ := mpool_chunk_t_rec (type_fixpoint mpool_chunk_t_rec) (r__, entry_size)
  }

  rc_omit_unused [GlobalG GF] [LockG GF] in
  theorem mpool_chunk_t_unfold (entry_size : Nat) (len : Nat):
    TypeEquiv (GF := GF) (len @@ mpool_chunk_t entry_size) (
      ((0 < len) @@ (optional (ty_of_rty (&own (
        ∃ₜ (size : Int) (next : Nat) (ly : layout),
        let «local» : Nat := Int.toNat (Z.quot size entry_size);
        constrained (padded (struct struct_mpool_chunk [
          (size @@ (int (size_t))) ,
          (next @@ (mpool_chunk_t (entry_size)))
        ]) struct_mpool_chunk ly) iprop(
          ⌜(entry_size : Int) ∣ size⌝ ∗
          ⌜len = «local» + next⌝ ∗
          ⌜«local» > 0⌝ ∗
          ⌜ly = ly_with_align (Int.toNat size) entry_size⌝
        )
      ))) null))
    )
  := by apply (type_fixpoint_unfold2 mpool_chunk_t_rec (len, entry_size))

  @[reducible] def mpool_chunk_t_simplify_hyp_place_inst_generated (entry_size : Nat) (len : Nat) :=
    [instance simplify_hyp_place_eq _ _ (mpool_chunk_t_unfold (GF := GF) (entry_size : Nat) len) with 100]
  attribute [instance 1001 - 0, li_instance] mpool_chunk_t_simplify_hyp_place_inst_generated
  @[reducible] def mpool_chunk_t_simplify_goal_place_inst_generated (entry_size : Nat) (len : Nat) :=
    [instance simplify_goal_place_eq _ _ (mpool_chunk_t_unfold (GF := GF) (entry_size : Nat) len) with 100]
  attribute [instance 1001 - 0, li_instance] mpool_chunk_t_simplify_goal_place_inst_generated

  @[reducible] def mpool_chunk_t_simplify_hyp_val_inst_generated (entry_size : Nat) (len : Nat) :=
    [instance simplify_hyp_val_eq _ _ (mpool_chunk_t_unfold (GF := GF) (entry_size : Nat) len) with 100]
  attribute [instance 1001 - 0, li_instance] mpool_chunk_t_simplify_hyp_val_inst_generated
  @[reducible] def mpool_chunk_t_simplify_goal_val_inst_generated (entry_size : Nat) (len : Nat) :=
    [instance simplify_goal_val_eq _ _ (mpool_chunk_t_unfold (GF := GF) (entry_size : Nat) len) with 100]
  attribute [instance 1001 - 0, li_instance] mpool_chunk_t_simplify_goal_val_inst_generated

  /- Definition of type [mpool_entry_t]. -/
  def mpool_entry_t_rec : (Nat × Nat → RefinedType GF) → (Nat × Nat → RefinedType GF) := (fun _self patt__ =>
    let len := patt__.1;
    let entry_size := patt__.2;
    ((0 < len) @@ (optional (ty_of_rty (&own (
      ∃ₜ (nextlen : Nat),
      constrained (padded (struct struct_mpool_entry [
        (_self (nextlen, (entry_size)))
      ]) struct_mpool_entry (ly_with_align entry_size entry_size)) iprop(
        ⌜len = nextlen + 1⌝
      )
    ))) null))
  )
  hint_opaque mpool_entry_t_rec : typeclass_instances

  @[li_instance] instance mpool_entry_t_rec_le : TypeMono (GF := GF) mpool_entry_t_rec := by solve_type_proper

  def mpool_entry_t (entry_size : Nat) : RType GF (Nat) := {
    rty r__ := mpool_entry_t_rec (type_fixpoint mpool_entry_t_rec) (r__, entry_size)
  }

  rc_omit_unused [GlobalG GF] [LockG GF] in
  theorem mpool_entry_t_unfold (entry_size : Nat) (len : Nat):
    TypeEquiv (GF := GF) (len @@ mpool_entry_t entry_size) (
      ((0 < len) @@ (optional (ty_of_rty (&own (
        ∃ₜ (nextlen : Nat),
        constrained (padded (struct struct_mpool_entry [
          (nextlen @@ (mpool_entry_t (entry_size)))
        ]) struct_mpool_entry (ly_with_align entry_size entry_size)) iprop(
          ⌜len = nextlen + 1⌝
        )
      ))) null))
    )
  := by apply (type_fixpoint_unfold2 mpool_entry_t_rec (len, entry_size))

  @[reducible] def mpool_entry_t_simplify_hyp_place_inst_generated (entry_size : Nat) (len : Nat) :=
    [instance simplify_hyp_place_eq _ _ (mpool_entry_t_unfold (GF := GF) (entry_size : Nat) len) with 100]
  attribute [instance 1001 - 0, li_instance] mpool_entry_t_simplify_hyp_place_inst_generated
  @[reducible] def mpool_entry_t_simplify_goal_place_inst_generated (entry_size : Nat) (len : Nat) :=
    [instance simplify_goal_place_eq _ _ (mpool_entry_t_unfold (GF := GF) (entry_size : Nat) len) with 100]
  attribute [instance 1001 - 0, li_instance] mpool_entry_t_simplify_goal_place_inst_generated

  @[reducible] def mpool_entry_t_simplify_hyp_val_inst_generated (entry_size : Nat) (len : Nat) :=
    [instance simplify_hyp_val_eq _ _ (mpool_entry_t_unfold (GF := GF) (entry_size : Nat) len) with 100]
  attribute [instance 1001 - 0, li_instance] mpool_entry_t_simplify_hyp_val_inst_generated
  @[reducible] def mpool_entry_t_simplify_goal_val_inst_generated (entry_size : Nat) (len : Nat) :=
    [instance simplify_goal_val_eq _ _ (mpool_entry_t_unfold (GF := GF) (entry_size : Nat) len) with 100]
  attribute [instance 1001 - 0, li_instance] mpool_entry_t_simplify_goal_val_inst_generated

  /- Definition of type [mpool]. -/
  def mpool_rec : (Nat × Nat → RefinedType GF) → (Nat × Nat → RefinedType GF) := (fun _self patt__ =>
    let entries := patt__.1;
    let entry_size := patt__.2;
    ∃ₜ (lid : lock_id),
    constrained (struct struct_mpool [
      (entry_size @@ (int (size_t))) ,
      (spinlock (lid)) ,
      ((tylocked_ex (lid) ("locked") (entries) (fun entries =>
        ∃ₜ (entries_in_chunks : Nat) (entries_in_entry_list : Nat),
        constrained (struct struct_mpool_locked_inner [
          (entries_in_chunks @@ (mpool_chunk_t (entry_size))) ,
          (entries_in_entry_list @@ (mpool_entry_t (entry_size)))
        ]) iprop(
          ⌜entries = entries_in_chunks + entries_in_entry_list⌝
        )
      ))) ,
      (ty_of_rty (optionalO (fun _ : Unit =>
        ty_of_rty (&shr (∃ₜ n, _self (n, (entry_size))))
      ) null))
    ]) iprop(
      ⌜is_power_of_two entry_size⌝ ∗
      ⌜layout_of struct_mpool_entry ⊑ ly_with_align entry_size entry_size⌝ ∗
      ⌜layout_of struct_mpool_chunk ⊑ ly_with_align entry_size entry_size⌝
    )
  )
  hint_opaque mpool_rec : typeclass_instances

  @[li_instance] instance mpool_rec_le : TypeMono (GF := GF) mpool_rec := by solve_type_proper

  -- upstream's name repeats its module's namespace component; iris-lean's dupNamespace linter is off for this declaration only
  set_option linter.iris.dupNamespace false in
  def mpool (entry_size : Nat) : RType GF (Nat) := {
    rty r__ := mpool_rec (type_fixpoint mpool_rec) (r__, entry_size)
  }

  rc_omit_unused [GlobalG GF] in
  theorem mpool_unfold (entry_size : Nat) (entries : Nat):
    TypeEquiv (GF := GF) (entries @@ mpool entry_size) (
      ∃ₜ (lid : lock_id),
      constrained (struct struct_mpool [
        (entry_size @@ (int (size_t))) ,
        (spinlock (lid)) ,
        ((tylocked_ex (lid) ("locked") (entries) (fun entries =>
          ∃ₜ (entries_in_chunks : Nat) (entries_in_entry_list : Nat),
          constrained (struct struct_mpool_locked_inner [
            (entries_in_chunks @@ (mpool_chunk_t (entry_size))) ,
            (entries_in_entry_list @@ (mpool_entry_t (entry_size)))
          ]) iprop(
            ⌜entries = entries_in_chunks + entries_in_entry_list⌝
          )
        ))) ,
        (ty_of_rty (optionalO (fun _ : Unit =>
          ty_of_rty (&shr (∃ₜ n, n @@ (mpool (entry_size))))
        ) null))
      ]) iprop(
        ⌜is_power_of_two entry_size⌝ ∗
        ⌜layout_of struct_mpool_entry ⊑ ly_with_align entry_size entry_size⌝ ∗
        ⌜layout_of struct_mpool_chunk ⊑ ly_with_align entry_size entry_size⌝
      )
    )
  := by apply (type_fixpoint_unfold2 mpool_rec (entries, entry_size))

  @[reducible] def mpool_simplify_hyp_place_inst_generated (entry_size : Nat) (entries : Nat) :=
    [instance simplify_hyp_place_eq _ _ (mpool_unfold (GF := GF) (entry_size : Nat) entries) with 100]
  attribute [instance 1001 - 0, li_instance] mpool_simplify_hyp_place_inst_generated
  @[reducible] def mpool_simplify_goal_place_inst_generated (entry_size : Nat) (entries : Nat) :=
    [instance simplify_goal_place_eq _ _ (mpool_unfold (GF := GF) (entry_size : Nat) entries) with 100]
  attribute [instance 1001 - 0, li_instance] mpool_simplify_goal_place_inst_generated

  @[reducible] def mpool_simplify_hyp_val_inst_generated (entry_size : Nat) (entries : Nat) :=
    [instance simplify_hyp_val_eq _ _ (mpool_unfold (GF := GF) (entry_size : Nat) entries) with 100]
  attribute [instance 1001 - 0, li_instance] mpool_simplify_hyp_val_inst_generated
  @[reducible] def mpool_simplify_goal_val_inst_generated (entry_size : Nat) (entries : Nat) :=
    [instance simplify_goal_val_eq _ _ (mpool_unfold (GF := GF) (entry_size : Nat) entries) with 100]
  attribute [instance 1001 - 0, li_instance] mpool_simplify_goal_val_inst_generated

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

  /- Specifications for function [round_pointer_up]. -/
  def type_of_round_pointer_up : loc × loc × Nat → FnParams GF :=
    fn(∀ (p, size, align) : loc × loc × Nat; (ty_of_rty (&own (place (p)))), (align @@ (int (size_t))), (size @@ (&own (uninit (size_t)))); True)
      → ∃ diff : Int, (ty_of_rty (&own (place (p +ₗ diff)))); (size ◁ₗ (diff @@ (int (size_t)))) ∗ ⌜0 ≤ diff ∧ diff < align⌝ ∗ ⌜aligned_to (p +ₗ diff) align⌝

  /- Specifications for function [mpool_add_chunk]. -/
  def type_of_mpool_add_chunk : loc × OwnState × Nat × Nat × Int → FnParams GF :=
    fn(∀ (p, q, n, entry_size, size) : loc × OwnState × Nat × Nat × Int; (p @@ (&frac{q} (n @@ (mpool (entry_size))))), (ty_of_rty (&own (uninit (ly_with_align (Int.toNat size) entry_size)))), (size @@ (int (size_t))); ⌜(entry_size : Int) ∣ size⌝)
      → ∃ () : Unit, ((decide (0 < size)) @@ (builtin_boolean)); (p ◁ₗ{q} ((n + Int.toNat (Z.quot size entry_size)) @@ (mpool (entry_size))))

  /- Specifications for function [mpool_free]. -/
  def type_of_mpool_free : loc × OwnState × Nat × Nat × loc → FnParams GF :=
    fn(∀ (p, q, n, entry_size, ptr) : loc × OwnState × Nat × Nat × loc; (p @@ (&frac{q} (n @@ (mpool (entry_size))))), (ptr @@ (&own (uninit (ly_with_align entry_size entry_size)))); True)
      → ∃ () : Unit, (void); (p ◁ₗ{q} ((n + 1) @@ (mpool (entry_size))))

  /- Specifications for function [mpool_init]. -/
  def type_of_mpool_init : loc × Nat → FnParams GF :=
    fn(∀ (p, entry_size) : loc × Nat; (p @@ (&own (uninit (struct_mpool)))), (entry_size @@ (int (size_t))); ⌜layout_of struct_mpool_entry ⊑ ly_with_align entry_size entry_size⌝ ∗ ⌜layout_of struct_mpool_chunk ⊑ ly_with_align entry_size entry_size⌝ ∗ ⌜is_power_of_two entry_size⌝)
      → ∃ () : Unit, (void); (p ◁ₗ ((0) @@ (mpool (entry_size))))

  /- Specifications for function [mpool_init_from]. -/
  def type_of_mpool_init_from : loc × Nat × OwnState × Nat × loc → FnParams GF :=
    fn(∀ (p, entry_size, q, entries, «from») : loc × Nat × OwnState × Nat × loc; (p @@ (&own (uninit (struct_mpool)))), («from» @@ (&frac{q} (entries @@ (mpool (entry_size))))); True)
      → ∃ rentries : Nat, (void); (p ◁ₗ (rentries @@ (mpool (entry_size)))) ∗ («from» ◁ₗ{q} ((0) @@ (mpool (entry_size)))) ∗ ⌜q = .Own → rentries = entries⌝

  /- Specifications for function [mpool_init_with_fallback]. -/
  def type_of_mpool_init_with_fallback : loc × Nat × OwnState × Nat × loc → FnParams GF :=
    fn(∀ (p, entry_size, _q, entries, fallback) : loc × Nat × OwnState × Nat × loc; (p @@ (&own (uninit (struct_mpool)))), (fallback @@ (&shr (entries @@ (mpool (entry_size))))); True)
      → ∃ () : Unit, (void); (p ◁ₗ ((0) @@ (mpool (entry_size))))

  /- Specifications for function [mpool_fini]. -/
  def type_of_mpool_fini : loc × Nat × Nat → FnParams GF :=
    fn(∀ (p, n, entry_size) : loc × Nat × Nat; (p @@ (&own (n @@ (mpool (entry_size))))); True)
      → ∃ () : Unit, (void); (p ◁ₗ (uninit (struct_mpool)))

  /- Specifications for function [mpool_alloc_no_fallback]. -/
  def type_of_mpool_alloc_no_fallback : loc × OwnState × Nat × Nat → FnParams GF :=
    fn(∀ (p, q, n, entry_size) : loc × OwnState × Nat × Nat; (p @@ (&frac{q} (n @@ (mpool (entry_size))))); True)
      → ∃ b : Bool, (b @@ (optional (ty_of_rty (&own (uninit (ly_with_align entry_size entry_size)))) null)); (p ◁ₗ{q} ((n - 1) @@ (mpool (entry_size)))) ∗ ⌜q = .Own → (b = true ↔ 0 < n)⌝

  /- Specifications for function [mpool_alloc]. -/
  def type_of_mpool_alloc : loc × OwnState × Nat × Nat → FnParams GF :=
    fn(∀ (p, q, n, entry_size) : loc × OwnState × Nat × Nat; (p @@ (&frac{q} (n @@ (mpool (entry_size))))); True)
      → ∃ b : Bool, (b @@ (optional (ty_of_rty (&own (uninit (ly_with_align entry_size entry_size)))) null)); (p ◁ₗ{q} ((n - 1) @@ (mpool (entry_size)))) ∗ ⌜q = .Own → 0 < n → b = true⌝

  /- Specifications for function [mpool_alloc_contiguous_no_fallback]. -/
  def type_of_mpool_alloc_contiguous_no_fallback : loc × OwnState × Nat × Nat × Nat × Nat → FnParams GF :=
    fn(∀ (p, q, n, entry_size, count, align) : loc × OwnState × Nat × Nat × Nat × Nat; (p @@ (&frac{q} (n @@ (mpool (entry_size))))), (count @@ (int (size_t))), (align @@ (int (size_t))); ⌜(align * entry_size + count * entry_size : Int) ∈ size_t⌝ ∗ ⌜is_power_of_two align⌝)
      → ∃ n2 : Nat, (ty_of_rty (optionalO (fun _ : Unit =>
        ty_of_rty (&own (uninit (ly_with_align (count * entry_size) (align * entry_size))))
      ) null)); (p ◁ₗ{q} (n2 @@ (mpool (entry_size)))) ∗ ⌜q = .Own → n2 ≤ n⌝

  /- Specifications for function [mpool_alloc_contiguous]. -/
  def type_of_mpool_alloc_contiguous : loc × OwnState × Nat × Nat × Nat × Nat → FnParams GF :=
    fn(∀ (p, q, n, entry_size, count, align) : loc × OwnState × Nat × Nat × Nat × Nat; (p @@ (&frac{q} (n @@ (mpool (entry_size))))), (count @@ (int (size_t))), (align @@ (int (size_t))); ⌜(align * entry_size + count * entry_size : Int) ∈ size_t⌝ ∗ ⌜is_power_of_two align⌝)
      → ∃ n2 : Nat, (ty_of_rty (optionalO (fun _ : Unit =>
        ty_of_rty (&own (uninit (ly_with_align (count * entry_size) (align * entry_size))))
      ) null)); (p ◁ₗ{q} (n2 @@ (mpool (entry_size)))) ∗ ⌜q = .Own → n2 ≤ n⌝
end spec

hint_opaque mpool_chunk_t_rec : typeclass_instances
hint_opaque mpool_chunk_t : typeclass_instances
hint_opaque mpool_entry_t_rec : typeclass_instances
hint_opaque mpool_entry_t : typeclass_instances
hint_opaque mpool_rec : typeclass_instances
hint_opaque mpool : typeclass_instances
end RefinedCExamples.examples.mpool.generated_spec
