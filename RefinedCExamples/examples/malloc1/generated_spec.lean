import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.malloc1.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.malloc1.generated_code
namespace RefinedCExamples.examples.malloc1.generated_spec

/- Generated from [examples/malloc1.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Definition of type [freelist_t]. -/
  def freelist_t_rec : (Nat × Nat → RefinedType GF) → (Nat × Nat → RefinedType GF) := (fun _self patt__ =>
    let len := patt__.1;
    let entry_size := patt__.2;
    ((0 < len) @@ (optional (ty_of_rty (&own (
      ∃ₜ (nextlen : Nat),
      constrained (padded (struct struct_freelist [
        (_self (nextlen, (entry_size)))
      ]) struct_freelist (ly_with_align entry_size entry_size)) iprop(
        ⌜len = nextlen + 1⌝
      )
    ))) null))
  )
  hint_opaque freelist_t_rec : typeclass_instances

  @[li_instance] instance freelist_t_rec_le : TypeMono (GF := GF) freelist_t_rec := by solve_type_proper

  def freelist_t (entry_size : Nat) : RType GF (Nat) := {
    rty r__ := freelist_t_rec (type_fixpoint freelist_t_rec) (r__, entry_size)
  }

  rc_omit_unused [GlobalG GF] in
  theorem freelist_t_unfold (entry_size : Nat) (len : Nat):
    TypeEquiv (GF := GF) (len @@ freelist_t entry_size) (
      ((0 < len) @@ (optional (ty_of_rty (&own (
        ∃ₜ (nextlen : Nat),
        constrained (padded (struct struct_freelist [
          (nextlen @@ (freelist_t (entry_size)))
        ]) struct_freelist (ly_with_align entry_size entry_size)) iprop(
          ⌜len = nextlen + 1⌝
        )
      ))) null))
    )
  := by apply (type_fixpoint_unfold2 freelist_t_rec (len, entry_size))

  @[reducible] def freelist_t_simplify_hyp_place_inst_generated (entry_size : Nat) (len : Nat) :=
    [instance simplify_hyp_place_eq _ _ (freelist_t_unfold (GF := GF) (entry_size : Nat) len) with 100]
  attribute [instance 1001 - 0, li_instance] freelist_t_simplify_hyp_place_inst_generated
  @[reducible] def freelist_t_simplify_goal_place_inst_generated (entry_size : Nat) (len : Nat) :=
    [instance simplify_goal_place_eq _ _ (freelist_t_unfold (GF := GF) (entry_size : Nat) len) with 100]
  attribute [instance 1001 - 0, li_instance] freelist_t_simplify_goal_place_inst_generated

  @[reducible] def freelist_t_simplify_hyp_val_inst_generated (entry_size : Nat) (len : Nat) :=
    [instance simplify_hyp_val_eq _ _ (freelist_t_unfold (GF := GF) (entry_size : Nat) len) with 100]
  attribute [instance 1001 - 0, li_instance] freelist_t_simplify_hyp_val_inst_generated
  @[reducible] def freelist_t_simplify_goal_val_inst_generated (entry_size : Nat) (len : Nat) :=
    [instance simplify_goal_val_eq _ _ (freelist_t_unfold (GF := GF) (entry_size : Nat) len) with 100]
  attribute [instance 1001 - 0, li_instance] freelist_t_simplify_goal_val_inst_generated

  /- Definition of type [slab]. -/
  def slab_rec : (Nat × Nat → RefinedType GF) → (Nat × Nat → RefinedType GF) := (fun _self patt__ =>
    let len := patt__.1;
    let entry_size := patt__.2;
    ∃ₜ (entries_in_chunk : Nat) (entries_in_entry_list : Nat) (chunk_p : loc),
    constrained (struct struct_slab [
      ((entries_in_chunk * entry_size) @@ (int (size_t))) ,
      (entry_size @@ (int (size_t))) ,
      (chunk_p @@ (&own (uninit (ly_with_align (entries_in_chunk * entry_size) entry_size)))) ,
      (entries_in_entry_list @@ (freelist_t (entry_size)))
    ]) iprop(
      ⌜(layout_of struct_freelist) ⊑ ly_with_align entry_size entry_size⌝ ∗
      ⌜len = entries_in_chunk + entries_in_entry_list⌝
    )
  )
  hint_opaque slab_rec : typeclass_instances

  @[li_instance] instance slab_rec_le : TypeMono (GF := GF) slab_rec := by solve_type_proper

  def slab (entry_size : Nat) : RType GF (Nat) := {
    rty r__ := slab_rec (type_fixpoint slab_rec) (r__, entry_size)
  }

  rc_omit_unused [GlobalG GF] in
  theorem slab_unfold (entry_size : Nat) (len : Nat):
    TypeEquiv (GF := GF) (len @@ slab entry_size) (
      ∃ₜ (entries_in_chunk : Nat) (entries_in_entry_list : Nat) (chunk_p : loc),
      constrained (struct struct_slab [
        ((entries_in_chunk * entry_size) @@ (int (size_t))) ,
        (entry_size @@ (int (size_t))) ,
        (chunk_p @@ (&own (uninit (ly_with_align (entries_in_chunk * entry_size) entry_size)))) ,
        (entries_in_entry_list @@ (freelist_t (entry_size)))
      ]) iprop(
        ⌜(layout_of struct_freelist) ⊑ ly_with_align entry_size entry_size⌝ ∗
        ⌜len = entries_in_chunk + entries_in_entry_list⌝
      )
    )
  := by apply (type_fixpoint_unfold2 slab_rec (len, entry_size))

  @[reducible] def slab_simplify_hyp_place_inst_generated (entry_size : Nat) (len : Nat) :=
    [instance simplify_hyp_place_eq _ _ (slab_unfold (GF := GF) (entry_size : Nat) len) with 100]
  attribute [instance 1001 - 0, li_instance] slab_simplify_hyp_place_inst_generated
  @[reducible] def slab_simplify_goal_place_inst_generated (entry_size : Nat) (len : Nat) :=
    [instance simplify_goal_place_eq _ _ (slab_unfold (GF := GF) (entry_size : Nat) len) with 100]
  attribute [instance 1001 - 0, li_instance] slab_simplify_goal_place_inst_generated

  @[reducible] def slab_simplify_hyp_val_inst_generated (entry_size : Nat) (len : Nat) :=
    [instance simplify_hyp_val_eq _ _ (slab_unfold (GF := GF) (entry_size : Nat) len) with 100]
  attribute [instance 1001 - 0, li_instance] slab_simplify_hyp_val_inst_generated
  @[reducible] def slab_simplify_goal_val_inst_generated (entry_size : Nat) (len : Nat) :=
    [instance simplify_goal_val_eq _ _ (slab_unfold (GF := GF) (entry_size : Nat) len) with 100]
  attribute [instance 1001 - 0, li_instance] slab_simplify_goal_val_inst_generated

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [slab_init]. -/
  def type_of_slab_init : loc × loc × Nat × Nat → FnParams GF :=
    fn(∀ (p, chunk_p, n, entry_size) : loc × loc × Nat × Nat; (p @@ (&own (uninit (struct_slab)))), (chunk_p @@ (&own (uninit (ly_with_align (n * entry_size) entry_size)))), ((n * entry_size) @@ (int (size_t))), (entry_size @@ (int (size_t))); ⌜(layout_of struct_freelist) ⊑ ly_with_align entry_size entry_size⌝)
      → ∃ () : Unit, (void); (p ◁ₗ (ty_of_rty (slab (entry_size))))

  /- Specifications for function [slab_alloc]. -/
  def type_of_slab_alloc : loc × Nat × Nat → FnParams GF :=
    fn(∀ (p, n, entry_size) : loc × Nat × Nat; (p @@ (&own (n @@ (slab (entry_size))))); True)
      → ∃ () : Unit, ((0 < n) @@ (optional (ty_of_rty (&own (uninit (ly_with_align entry_size entry_size)))) null)); (p ◁ₗ ((n - 1) @@ (slab (entry_size))))

  /- Specifications for function [slab_free]. -/
  def type_of_slab_free : loc × loc × Nat × Nat → FnParams GF :=
    fn(∀ (p, fp, n, entry_size) : loc × loc × Nat × Nat; (p @@ (&own (n @@ (slab (entry_size))))), (fp @@ (&own (uninit (ly_with_align entry_size entry_size)))); True)
      → ∃ () : Unit, (void); (p ◁ₗ ((n + 1) @@ (slab (entry_size))))
end spec

hint_opaque freelist_t_rec : typeclass_instances
hint_opaque freelist_t : typeclass_instances
hint_opaque slab_rec : typeclass_instances
hint_opaque slab : typeclass_instances
end RefinedCExamples.examples.malloc1.generated_spec
