import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.tutorial.t08_tree.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.tutorial.t08_tree.t08_tree_extra
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.tutorial.t08_tree.generated_code
open RefinedCExamples.tutorial.t08_tree.t08_tree_extra
namespace RefinedCExamples.tutorial.t08_tree.generated_spec

/- Generated from [tutorial/t08_tree.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Inlined code. -/

  def talloc_initialized : IProp GF := initialized "allocator_state" ()

  /- Definition of type [tree_t]. -/
  def tree_t_rec : ((tree Int) → RefinedType GF) → ((tree Int) → RefinedType GF) := (fun _self t =>
    ((node_data t) @@ (optionalO (fun patt__ =>
      let l := patt__.1;
      let k := patt__.2.1;
      let r := patt__.2.2;
      ty_of_rty (&own (
        struct struct_tree [
          (_self (l)) ,
          (_self (r)) ,
          (k @@ (int (i32)))
        ]
      ))
    ) null))
  )
  hint_opaque tree_t_rec : typeclass_instances

  @[li_instance] instance tree_t_rec_le : TypeMono (GF := GF) tree_t_rec := by solve_type_proper

  def tree_t : RType GF ((tree Int)) := {
    rty r__ := tree_t_rec (type_fixpoint tree_t_rec) r__
  }

  rc_omit_unused [GlobalG GF] in
  theorem tree_t_unfold (t : (tree Int)):
    TypeEquiv (GF := GF) (t @@ tree_t) (
      ((node_data t) @@ (optionalO (fun patt__ =>
        let l := patt__.1;
        let k := patt__.2.1;
        let r := patt__.2.2;
        ty_of_rty (&own (
          struct struct_tree [
            (l @@ tree_t) ,
            (r @@ tree_t) ,
            (k @@ (int (i32)))
          ]
        ))
      ) null))
    )
  := by apply (type_fixpoint_unfold2 tree_t_rec t)

  @[reducible] def tree_t_simplify_hyp_place_inst_generated (t : (tree Int)) :=
    [instance simplify_hyp_place_eq _ _ (tree_t_unfold (GF := GF) t) with 100]
  attribute [instance 1001 - 0, li_instance] tree_t_simplify_hyp_place_inst_generated
  @[reducible] def tree_t_simplify_goal_place_inst_generated (t : (tree Int)) :=
    [instance simplify_goal_place_eq _ _ (tree_t_unfold (GF := GF) t) with 100]
  attribute [instance 1001 - 0, li_instance] tree_t_simplify_goal_place_inst_generated

  @[reducible] def tree_t_simplify_hyp_val_inst_generated (t : (tree Int)) :=
    [instance simplify_hyp_val_eq _ _ (tree_t_unfold (GF := GF) t) with 100]
  attribute [instance 1001 - 0, li_instance] tree_t_simplify_hyp_val_inst_generated
  @[reducible] def tree_t_simplify_goal_val_inst_generated (t : (tree Int)) :=
    [instance simplify_goal_val_eq _ _ (tree_t_unfold (GF := GF) t) with 100]
  attribute [instance 1001 - 0, li_instance] tree_t_simplify_goal_val_inst_generated

  /- Definition of type [stree_t]. -/
  def stree_t_rec : ((gset Int) → RefinedType GF) → ((gset Int) → RefinedType GF) := (fun _self s =>
    (∃ₜ t, constrained (t @@ (tree_t)) iprop(⌜tree_rel s t⌝))
  )
  hint_opaque stree_t_rec : typeclass_instances

  @[li_instance] instance stree_t_rec_le : TypeMono (GF := GF) stree_t_rec := by solve_type_proper

  def stree_t : RType GF ((gset Int)) := {
    rty r__ := stree_t_rec (type_fixpoint stree_t_rec) r__
  }

  rc_omit_unused [GlobalG GF] in
  theorem stree_t_unfold (s : (gset Int)):
    TypeEquiv (GF := GF) (s @@ stree_t) (
      (∃ₜ t, constrained (t @@ (tree_t)) iprop(⌜tree_rel s t⌝))
    )
  := by apply (type_fixpoint_unfold2 stree_t_rec s)

  @[reducible] def stree_t_simplify_hyp_place_inst_generated (s : (gset Int)) :=
    [instance simplify_hyp_place_eq _ _ (stree_t_unfold (GF := GF) s) with 90]
  attribute [instance 1001 - 0, li_instance] stree_t_simplify_hyp_place_inst_generated
  @[reducible] def stree_t_simplify_goal_place_inst_generated (s : (gset Int)) :=
    [instance simplify_goal_place_eq _ _ (stree_t_unfold (GF := GF) s) with 90]
  attribute [instance 1001 - 0, li_instance] stree_t_simplify_goal_place_inst_generated

  @[reducible] def stree_t_simplify_hyp_val_inst_generated (s : (gset Int)) :=
    [instance simplify_hyp_val_eq _ _ (stree_t_unfold (GF := GF) s) with 90]
  attribute [instance 1001 - 0, li_instance] stree_t_simplify_hyp_val_inst_generated
  @[reducible] def stree_t_simplify_goal_val_inst_generated (s : (gset Int)) :=
    [instance simplify_goal_val_eq _ _ (stree_t_unfold (GF := GF) s) with 90]
  attribute [instance 1001 - 0, li_instance] stree_t_simplify_goal_val_inst_generated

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
    fn(∀ () : Unit; True) → ∃ () : Unit, (leaf @@ (tree_t)); True

  /- Specifications for function [init]. -/
  def type_of_init : Int → FnParams GF :=
    fn(∀ k : Int; (k @@ (int (i32))); (talloc_initialized))
      → ∃ () : Unit, ((node leaf k leaf) @@ (tree_t)); True

  /- Specifications for function [node]. -/
  def type_of_node : (tree Int) × Int × (tree Int) → FnParams GF :=
    fn(∀ (l, k, r) : (tree Int) × Int × (tree Int); (l @@ (tree_t)), (k @@ (int (i32))), (r @@ (tree_t)); (talloc_initialized))
      → ∃ () : Unit, ((node l k r) @@ (tree_t)); True

  /- Specifications for function [free_tree]. -/
  def type_of_free_tree : loc → FnParams GF :=
    fn(∀ p : loc; (p @@ (&own (ty_of_rty (tree_t)))); (talloc_initialized))
      → ∃ () : Unit, (void); (p ◁ₗ (uninit (void*)))

  /- Specifications for function [member_rec]. -/
  def type_of_member_rec : loc × (tree Int) × Int → FnParams GF :=
    fn(∀ (p, t, k) : loc × (tree Int) × Int; (p @@ (&own (t @@ (tree_t)))), (k @@ (int (i32))); True)
      → ∃ b : Bool, (b @@ (builtin_boolean)); (p ◁ₗ (t @@ (tree_t))) ∗ ⌜b = true ↔ tree_member k t = true⌝

  /- Specifications for function [member]. -/
  def type_of_member : loc × (tree Int) × Int → FnParams GF :=
    fn(∀ (p, t, k) : loc × (tree Int) × Int; (p @@ (&own (t @@ (tree_t)))), (k @@ (int (i32))); True)
      → ∃ b : Bool, (b @@ (builtin_boolean)); (p ◁ₗ (t @@ (tree_t))) ∗ ⌜b = true ↔ tree_member k t = true⌝

  /- Specifications for function [insert_rec]. -/
  def type_of_insert_rec : loc × (tree Int) × Int → FnParams GF :=
    fn(∀ (p, t, k) : loc × (tree Int) × Int; (p @@ (&own (t @@ (tree_t)))), (k @@ (int (i32))); (talloc_initialized))
      → ∃ () : Unit, (void); (p ◁ₗ ((tree_insert k t) @@ (tree_t)))

  /- Specifications for function [insert]. -/
  def type_of_insert : loc × (tree Int) × Int → FnParams GF :=
    fn(∀ (p, t, k) : loc × (tree Int) × Int; (p @@ (&own (t @@ (tree_t)))), (k @@ (int (i32))); (talloc_initialized))
      → ∃ () : Unit, (void); (p ◁ₗ ((tree_insert k t) @@ (tree_t)))

  /- Specifications for function [tree_max]. -/
  def type_of_tree_max : loc × (tree Int) × Int × (tree Int) → FnParams GF :=
    fn(∀ (p, l, k, r) : loc × (tree Int) × Int × (tree Int); (p @@ (&own ((node l k r) @@ (tree_t)))); True)
      → ∃ res : Int, (res @@ (int (i32))); ⌜tree_max (node l k r) = some res⌝ ∗ (p ◁ₗ ((node l k r) @@ (tree_t)))

  /- Specifications for function [remove]. -/
  def type_of_remove : loc × (tree Int) × Int → FnParams GF :=
    fn(∀ (p, t, k) : loc × (tree Int) × Int; (p @@ (&own (t @@ (tree_t)))), (k @@ (int (i32))); (talloc_initialized))
      → ∃ () : Unit, (void); (p ◁ₗ ((tree_remove k t) @@ (tree_t)))

  /- Specifications for function [sempty]. -/
  def type_of_sempty : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, ((∅) @@ (stree_t)); True

  /- Specifications for function [sinit]. -/
  def type_of_sinit : Int → FnParams GF :=
    fn(∀ k : Int; (k @@ (int (i32))); (talloc_initialized))
      → ∃ () : Unit, (({k}) @@ (stree_t)); True

  /- Specifications for function [sfree_tree]. -/
  def type_of_sfree_tree : loc → FnParams GF :=
    fn(∀ p : loc; (p @@ (&own (ty_of_rty (stree_t)))); (talloc_initialized))
      → ∃ () : Unit, (void); (p ◁ₗ (uninit (void*)))

  /- Specifications for function [smember]. -/
  def type_of_smember : loc × (gset Int) × Int → FnParams GF :=
    fn(∀ (p, s, k) : loc × (gset Int) × Int; (p @@ (&own (s @@ (stree_t)))), (k @@ (int (i32))); True)
      → ∃ b : Bool, (b @@ (builtin_boolean)); (p ◁ₗ (s @@ (stree_t))) ∗ ⌜b = true ↔ k ∈ s⌝

  /- Specifications for function [sinsert]. -/
  def type_of_sinsert : loc × (gset Int) × Int → FnParams GF :=
    fn(∀ (p, s, k) : loc × (gset Int) × Int; (p @@ (&own (s @@ (stree_t)))), (k @@ (int (i32))); (talloc_initialized))
      → ∃ () : Unit, (void); (p ◁ₗ (({k} ∪ s) @@ (stree_t)))

  /- Specifications for function [sremove]. -/
  def type_of_sremove : loc × (gset Int) × Int → FnParams GF :=
    fn(∀ (p, s, k) : loc × (gset Int) × Int; (p @@ (&own (s @@ (stree_t)))), (k @@ (int (i32))); (talloc_initialized))
      → ∃ () : Unit, (void); (p ◁ₗ ((SDiff.sdiff s {k}) @@ (stree_t)))

  /- Specifications for function [main]. -/
  def type_of_main : Unit → FnParams GF :=
    fn(∀ () : Unit; (talloc_initialized))
      → ∃ () : Unit, ((0) @@ (int (i32))); True
end spec

hint_opaque tree_t_rec : typeclass_instances
hint_opaque tree_t : typeclass_instances
hint_opaque stree_t_rec : typeclass_instances
hint_opaque stree_t : typeclass_instances
end RefinedCExamples.tutorial.t08_tree.generated_spec
