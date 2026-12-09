import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.tutorial.t11_tree_set.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.tutorial.t11_tree_set.generated_code
namespace RefinedCExamples.tutorial.t11_tree_set.generated_spec

/- Generated from [tutorial/t11_tree_set.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Inlined code. -/

  def talloc_initialized : IProp GF := initialized "allocator_state" ()

  /- Definition of type [tree_t]. -/
  def tree_t_rec : ((gset Int) → RefinedType GF) → ((gset Int) → RefinedType GF) := (fun _self s =>
    ((s ≠ ∅) @@ (optional (ty_of_rty (&own (
      ∃ₜ (sl : gset Int) (sr : gset Int) (k : Int),
      constrained (struct struct_tree [
        (_self (sl)) ,
        (_self (sr)) ,
        (k @@ (int (size_t)))
      ]) iprop(
        ⌜s = sl ∪ {k} ∪ sr⌝ ∗
        ⌜set_Forall (fun i => i < k) sl⌝ ∗
        ⌜set_Forall (fun i => k < i) sr⌝
      )
    ))) null))
  )
  hint_opaque tree_t_rec : typeclass_instances

  @[li_instance] instance tree_t_rec_le : TypeMono (GF := GF) tree_t_rec := by solve_type_proper

  def tree_t : RType GF ((gset Int)) := {
    rty r__ := tree_t_rec (type_fixpoint tree_t_rec) r__
  }

  rc_omit_unused [GlobalG GF] in
  theorem tree_t_unfold (s : (gset Int)):
    TypeEquiv (GF := GF) (s @@ tree_t) (
      ((s ≠ ∅) @@ (optional (ty_of_rty (&own (
        ∃ₜ (sl : gset Int) (sr : gset Int) (k : Int),
        constrained (struct struct_tree [
          (sl @@ tree_t) ,
          (sr @@ tree_t) ,
          (k @@ (int (size_t)))
        ]) iprop(
          ⌜s = sl ∪ {k} ∪ sr⌝ ∗
          ⌜set_Forall (fun i => i < k) sl⌝ ∗
          ⌜set_Forall (fun i => k < i) sr⌝
        )
      ))) null))
    )
  := by apply (type_fixpoint_unfold2 tree_t_rec s)

  @[reducible] def tree_t_simplify_hyp_place_inst_generated (s : (gset Int)) :=
    [instance simplify_hyp_place_eq _ _ (tree_t_unfold (GF := GF) s) with 100]
  attribute [instance 1001 - 0, li_instance] tree_t_simplify_hyp_place_inst_generated
  @[reducible] def tree_t_simplify_goal_place_inst_generated (s : (gset Int)) :=
    [instance simplify_goal_place_eq _ _ (tree_t_unfold (GF := GF) s) with 100]
  attribute [instance 1001 - 0, li_instance] tree_t_simplify_goal_place_inst_generated

  @[reducible] def tree_t_simplify_hyp_val_inst_generated (s : (gset Int)) :=
    [instance simplify_hyp_val_eq _ _ (tree_t_unfold (GF := GF) s) with 100]
  attribute [instance 1001 - 0, li_instance] tree_t_simplify_hyp_val_inst_generated
  @[reducible] def tree_t_simplify_goal_val_inst_generated (s : (gset Int)) :=
    [instance simplify_goal_val_eq _ _ (tree_t_unfold (GF := GF) s) with 100]
  attribute [instance 1001 - 0, li_instance] tree_t_simplify_goal_val_inst_generated

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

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

  /- Specifications for function [empty]. -/
  def type_of_empty : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, ((∅) @@ (tree_t)); True

  /- Specifications for function [init]. -/
  def type_of_init : Int → FnParams GF :=
    fn(∀ k : Int; (k @@ (int (size_t))); (talloc_initialized))
      → ∃ () : Unit, (({k}) @@ (tree_t)); True

  /- Specifications for function [node]. -/
  def type_of_node : (gset Int) × Int × (gset Int) → FnParams GF :=
    fn(∀ (sl, k, sr) : (gset Int) × Int × (gset Int); (sl @@ (tree_t)), (k @@ (int (size_t))), (sr @@ (tree_t)); (talloc_initialized) ∗ ⌜set_Forall (fun i => i < k) sl⌝ ∗ ⌜set_Forall (fun i => k < i) sr⌝)
      → ∃ () : Unit, ((sl ∪ {k} ∪ sr) @@ (tree_t)); True

  /- Specifications for function [free_tree]. -/
  def type_of_free_tree : loc → FnParams GF :=
    fn(∀ p : loc; (p @@ (&own (ty_of_rty (tree_t)))); (talloc_initialized))
      → ∃ () : Unit, (void); (p ◁ₗ (uninit (void*)))

  /- Specifications for function [member_rec]. -/
  def type_of_member_rec : loc × (gset Int) × Int → FnParams GF :=
    fn(∀ (p, s, k) : loc × (gset Int) × Int; (p @@ (&own (s @@ (tree_t)))), (k @@ (int (size_t))); True)
      → ∃ () : Unit, ((decide (k ∈ s)) @@ (builtin_boolean)); (p ◁ₗ (s @@ (tree_t)))

  /- Specifications for function [member]. -/
  def type_of_member : loc × (gset Int) × Int → FnParams GF :=
    fn(∀ (p, s, k) : loc × (gset Int) × Int; (p @@ (&own (s @@ (tree_t)))), (k @@ (int (size_t))); True)
      → ∃ () : Unit, ((decide (k ∈ s)) @@ (builtin_boolean)); (p ◁ₗ (s @@ (tree_t)))

  /- Specifications for function [insert_rec]. -/
  def type_of_insert_rec : loc × (gset Int) × Int → FnParams GF :=
    fn(∀ (p, s, k) : loc × (gset Int) × Int; (p @@ (&own (s @@ (tree_t)))), (k @@ (int (size_t))); (talloc_initialized))
      → ∃ () : Unit, (void); (p ◁ₗ (({k} ∪ s) @@ (tree_t)))

  /- Specifications for function [insert]. -/
  def type_of_insert : loc × (gset Int) × Int → FnParams GF :=
    fn(∀ (p, s, k) : loc × (gset Int) × Int; (p @@ (&own (s @@ (tree_t)))), (k @@ (int (size_t))); (talloc_initialized))
      → ∃ () : Unit, (void); (p ◁ₗ (({k} ∪ s) @@ (tree_t)))

  /- Specifications for function [tree_max]. -/
  def type_of_tree_max : loc × (gset Int) → FnParams GF :=
    fn(∀ (p, s) : loc × (gset Int); (p @@ (&own (s @@ (tree_t)))); ⌜s ≠ ∅⌝)
      → ∃ m : Int, (m @@ (int (size_t))); ⌜m ∈ s⌝ ∗ ⌜set_Forall (fun i => i ≤ m) s⌝ ∗ (p ◁ₗ (s @@ (tree_t)))

  /- Specifications for function [remove]. -/
  def type_of_remove : loc × (gset Int) × Int → FnParams GF :=
    fn(∀ (p, s, k) : loc × (gset Int) × Int; (p @@ (&own (s @@ (tree_t)))), (k @@ (int (size_t))); (talloc_initialized))
      → ∃ () : Unit, (void); (p ◁ₗ ((SDiff.sdiff s {k}) @@ (tree_t)))

  /- Specifications for function [main]. -/
  def type_of_main : Unit → FnParams GF :=
    fn(∀ () : Unit; (talloc_initialized))
      → ∃ () : Unit, ((0) @@ (int (i32))); True
end spec

hint_opaque tree_t_rec : typeclass_instances
hint_opaque tree_t : typeclass_instances
end RefinedCExamples.tutorial.t11_tree_set.generated_spec
