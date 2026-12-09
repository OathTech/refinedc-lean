import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.mutable_map.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.Typing.Malloc
import RefinedCExamples.examples.mutable_map.mutable_map_extra
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.mutable_map.generated_code
open RefinedCExamples.examples.mutable_map.mutable_map_extra
namespace RefinedCExamples.examples.mutable_map.generated_spec

/- Generated from [examples/mutable_map.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Definition of type [item] (tagged union). -/
  def item_tag (c : item_ref GF) : Nat :=
    match c with
    | .Empty => 0
    | .Entry _ _ => 1
    | .Tombstone _ => 2
    

  @[li_instance] instance simpl_item_tag_Empty (c : item_ref GF) :
    SimplBoth (item_tag c = 0) (c = .Empty) := by intro _; constructor; cases c <;> naive_solver

  @[li_instance] instance simpl_item_tag_Empty_sym (c : item_ref GF) :
    SimplBoth (0 = item_tag c) (c = .Empty) := by intro _; constructor; cases c <;> naive_solver

  @[li_instance] instance simpl_item_tag_Entry (c : item_ref GF) :
    SimplBoth (item_tag c = 1) (∃ (key : Int) (ty : RefinedType GF), c = .Entry key ty) := by intro _; constructor; cases c <;> naive_solver

  @[li_instance] instance simpl_item_tag_Entry_sym (c : item_ref GF) :
    SimplBoth (1 = item_tag c) (∃ (key : Int) (ty : RefinedType GF), c = .Entry key ty) := by intro _; constructor; cases c <;> naive_solver

  @[li_instance] instance simpl_item_tag_Tombstone (c : item_ref GF) :
    SimplBoth (item_tag c = 2) (∃ (key : Int), c = .Tombstone key) := by intro _; constructor; cases c <;> naive_solver

  @[li_instance] instance simpl_item_tag_Tombstone_sym (c : item_ref GF) :
    SimplBoth (2 = item_tag c) (∃ (key : Int), c = .Tombstone key) := by intro _; constructor; cases c <;> naive_solver

  def item_tunion_info : tunion_info GF (item_ref GF) := {
    ti_base_layout := struct_item,
    ti_tag_field_name := "tag",
    ti_union_field_name := "u",
    ti_union_layout := union_item_union,
    ti_tag := item_tag,
    ti_type c :=
      match c with
      | .Empty => struct struct_empty [ (ty_of_rty (int (size_t)))]
      | .Entry key ty => struct struct_entry [ (key @@ (int (size_t))), (ty_of_rty (&own (ty)))]
      | .Tombstone key => struct struct_tombstone [ (key @@ (int (size_t)))],
    ti_base_layout_members := by done,
    ti_tags_valid r := by cases r <;> eauto
  }
  

  def item : RType GF (item_ref GF) := tunion item_tunion_info

  /- Definition of type [fixed_size_map]. -/
  def fixed_size_map_rec : ((gmap Int (RefinedType GF)) × (List (item_ref GF)) × Nat → RefinedType GF) → ((gmap Int (RefinedType GF)) × (List (item_ref GF)) × Nat → RefinedType GF) := (fun _self patt__ =>
    let mp := patt__.1;
    let items := patt__.2.1;
    let count := patt__.2.2;
    constrained (struct struct_fixed_size_map [
      (ty_of_rty (&own (malloced (ly_size struct_item * items.length) (array (struct_item) (items at_type item))))) ,
      (count @@ (int (size_t))) ,
      ((items.length) @@ (int (size_t)))
    ]) iprop(
      ⌜1 < (items.length : Int)⌝ ∗
      ⌜count = (items.filter (fun x => decide (x = item_ref.Empty))).length⌝ ∗
      ⌜0 < (count : Int)⌝ ∗
      ⌜fsm_invariant mp items⌝
    )
  )
  hint_opaque fixed_size_map_rec : typeclass_instances

  @[li_instance] instance fixed_size_map_rec_le : TypeMono (GF := GF) fixed_size_map_rec := by solve_type_proper

  def fixed_size_map : RType GF ((gmap Int (RefinedType GF)) × (List (item_ref GF)) × Nat) := {
    rty r__ := fixed_size_map_rec (type_fixpoint fixed_size_map_rec) r__
  }

  rc_omit_unused [GlobalG GF] in
  theorem fixed_size_map_unfold (patt__ : (gmap Int (RefinedType GF)) × (List (item_ref GF)) × Nat):
    TypeEquiv (GF := GF) (patt__ @@ fixed_size_map) (
      let mp := patt__.1;
      let items := patt__.2.1;
      let count := patt__.2.2;
      constrained (struct struct_fixed_size_map [
        (ty_of_rty (&own (malloced (ly_size struct_item * items.length) (array (struct_item) (items at_type item))))) ,
        (count @@ (int (size_t))) ,
        ((items.length) @@ (int (size_t)))
      ]) iprop(
        ⌜1 < (items.length : Int)⌝ ∗
        ⌜count = (items.filter (fun x => decide (x = item_ref.Empty))).length⌝ ∗
        ⌜0 < (count : Int)⌝ ∗
        ⌜fsm_invariant mp items⌝
      )
    )
  := by apply (type_fixpoint_unfold2 fixed_size_map_rec patt__)

  @[reducible] def fixed_size_map_simplify_hyp_place_inst_generated (patt__ : (gmap Int (RefinedType GF)) × (List (item_ref GF)) × Nat) :=
    [instance simplify_hyp_place_eq _ _ (fixed_size_map_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] fixed_size_map_simplify_hyp_place_inst_generated
  @[reducible] def fixed_size_map_simplify_goal_place_inst_generated (patt__ : (gmap Int (RefinedType GF)) × (List (item_ref GF)) × Nat) :=
    [instance simplify_goal_place_eq _ _ (fixed_size_map_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] fixed_size_map_simplify_goal_place_inst_generated

  @[reducible] def fixed_size_map_simplify_hyp_val_inst_generated (patt__ : (gmap Int (RefinedType GF)) × (List (item_ref GF)) × Nat) :=
    [instance simplify_hyp_val_eq _ _ (fixed_size_map_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] fixed_size_map_simplify_hyp_val_inst_generated
  @[reducible] def fixed_size_map_simplify_goal_val_inst_generated (patt__ : (gmap Int (RefinedType GF)) × (List (item_ref GF)) × Nat) :=
    [instance simplify_goal_val_eq _ _ (fixed_size_map_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] fixed_size_map_simplify_goal_val_inst_generated

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [safe_exit]. -/
  def type_of_safe_exit : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, (void); ⌜False⌝

  /- Specifications for function [malloc]. -/
  def type_of_malloc : Int → FnParams GF :=
    fn(∀ n : Int; (n @@ (int (size_t))); True)
      → ∃ () : Unit, (ty_of_rty (optionalO (fun _ : Unit =>
        ty_of_rty (&own (malloced (n) (uninit (ly_max_align n.toNat))))
      ) (null))); True

  /- Specifications for function [free]. -/
  def type_of_free : Int → FnParams GF :=
    fn(∀ n : Int; (ty_of_rty (&own (malloced_early (n) (uninit (ly_max_align n.toNat))))); True)
      → ∃ () : Unit, (void); True

  /- Specifications for function [xmalloc]. -/
  def type_of_xmalloc : Int → FnParams GF :=
    fn(∀ n : Int; (n @@ (int (size_t))); True)
      → ∃ () : Unit, (ty_of_rty (&own (malloced (n) (uninit (ly_max_align n.toNat))))); True

  /- Specifications for function [fsm_realloc_if_necessary]. -/
  def type_of_fsm_realloc_if_necessary : loc × (List (item_ref GF)) × Nat × (gmap Int (RefinedType GF)) → FnParams GF :=
    fn(∀ (m, items, count, mp) : loc × (List (item_ref GF)) × Nat × (gmap Int (RefinedType GF)); (m @@ (&own ((mp, items, count) @@ (fixed_size_map)))); True)
      → ∃ (items2, count2) : (List (item_ref GF)) × Nat, (void); (m ◁ₗ (((mp, items2, count2)) @@ (fixed_size_map))) ∗ ⌜(count : Int) ≤ count2⌝ ∗ ⌜1 < (count2 : Int)⌝ ∗ ⌜(items.length : Int) ≤ items2.length⌝

  /- Specifications for function [fsm_init]. -/
  def type_of_fsm_init : loc × Nat → FnParams GF :=
    fn(∀ (m, len) : loc × Nat; (m @@ (&own (uninit (struct_fixed_size_map)))), (len @@ (int (size_t))); ⌜1 < (len : Int)⌝ ∗ ⌜ly_size struct_item * len + 16 ≤ max_int size_t⌝)
      → ∃ () : Unit, (void); (m ◁ₗ (((∅, List.replicate len item_ref.Empty, len)) @@ (fixed_size_map)))

  /- Specifications for function [fsm_slot_for_key]. -/
  def type_of_fsm_slot_for_key : Nat × Int → FnParams GF :=
    fn(∀ (len, key) : Nat × Int; (len @@ (int (size_t))), (key @@ (int (size_t))); ⌜0 < len⌝)
      → ∃ () : Unit, ((slot_for_key_ref key len) @@ (int (size_t))); True

  /- Specifications for function [fsm_probe]. -/
  def type_of_fsm_probe : loc × (gmap Int (RefinedType GF)) × (List (item_ref GF)) × Int × Nat → FnParams GF :=
    fn(∀ (m, mp, items, key, count) : loc × (gmap Int (RefinedType GF)) × (List (item_ref GF)) × Int × Nat; (m @@ (&own (((mp, items, count)) @@ (fixed_size_map)))), (key @@ (int (size_t))); True)
      → ∃ n : Nat, (n @@ (int (size_t))); (m ◁ₗ (((mp, items, count)) @@ (fixed_size_map))) ∗ ⌜∃ x, items[n]? = some x ∧ probe_ref key items = some (n, x)⌝

  /- Specifications for function [fsm_insert]. -/
  def type_of_fsm_insert : loc × (gmap Int (RefinedType GF)) × (List (item_ref GF)) × Nat × Int × (RefinedType GF) → FnParams GF :=
    fn(∀ (m, mp, items, count, key, ty) : loc × (gmap Int (RefinedType GF)) × (List (item_ref GF)) × Nat × Int × (RefinedType GF); (m @@ (&own (((mp, items, count)) @@ (fixed_size_map)))), (key @@ (int (size_t))), (ty_of_rty (&own (ty))); True)
      → ∃ (items2, count2) : (List (item_ref GF)) × Nat, ((mp[key]?) @@ (optionalO (fun ty =>
        ty_of_rty (&own (ty))
      ) null)); (m ◁ₗ (((<[key := ty]> mp, items2, count2)) @@ (fixed_size_map))) ∗ ⌜(count : Int) - 1 ≤ count2⌝ ∗ ⌜(items.length : Int) ≤ items2.length⌝

  /- Specifications for function [fsm_get]. -/
  def type_of_fsm_get : loc × (gmap Int (RefinedType GF)) × (List (item_ref GF)) × Nat × Int → FnParams GF :=
    fn(∀ (m, mp, items, count, key) : loc × (gmap Int (RefinedType GF)) × (List (item_ref GF)) × Nat × Int; (m @@ (&own (((mp, items, count)) @@ (fixed_size_map)))), (key @@ (int (size_t))); True)
      → ∃ (p, items2) : loc × (List (item_ref GF)), ((mp[key]?) @@ (optionalO (fun ty =>
        p @@ (&own (ty))
      ) null)); (m ◁ₗ (((partial_alter (Option.map fun _ => place p) key mp, items2, count)) @@ (fixed_size_map)))

  /- Specifications for function [fsm_remove]. -/
  def type_of_fsm_remove : loc × (gmap Int (RefinedType GF)) × (List (item_ref GF)) × Nat × Int → FnParams GF :=
    fn(∀ (m, mp, items, count, key) : loc × (gmap Int (RefinedType GF)) × (List (item_ref GF)) × Nat × Int; (m @@ (&own (((mp, items, count)) @@ (fixed_size_map)))), (key @@ (int (size_t))); True)
      → ∃ items2 : (List (item_ref GF)), ((mp[key]?) @@ (optionalO (fun ty =>
        ty_of_rty (&own (ty))
      ) null)); (m ◁ₗ (((delete key mp, items2, count)) @@ (fixed_size_map)))

  /- Specifications for function [compute_min_count]. -/
  def type_of_compute_min_count : Int → FnParams GF :=
    fn(∀ n : Int; (n @@ (int (size_t))); ⌜1 < n⌝)
      → ∃ m : Int, (m @@ (int (size_t))); ⌜1 < m ∧ m ≤ n⌝
end spec

hint_opaque fixed_size_map_rec : typeclass_instances
hint_opaque fixed_size_map : typeclass_instances
end RefinedCExamples.examples.mutable_map.generated_spec
