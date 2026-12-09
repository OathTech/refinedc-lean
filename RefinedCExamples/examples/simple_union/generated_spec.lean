import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.simple_union.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.simple_union.generated_code
namespace RefinedCExamples.examples.simple_union.generated_spec

/- Generated from [examples/simple_union.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Inlined code. -/

  inductive item_ref (GF : BundledGFunctors) [TypeG GF] : Type where
    | Empty
    | Entry (key : Int) (ty : RefinedType GF)
    | Tombstone (key : Int)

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

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [test_item_set_empty]. -/
  def type_of_test_item_set_empty : loc → FnParams GF :=
    fn(∀ i : loc; (i @@ (&own (uninit (struct_item)))); True)
      → ∃ () : Unit, (void); (i ◁ₗ ((item_ref.Empty) @@ (item)))

  /- Specifications for function [test_item_set_entry]. -/
  def type_of_test_item_set_entry : loc × Int × (RefinedType GF) → FnParams GF :=
    fn(∀ (i, k, ty) : loc × Int × (RefinedType GF); (i @@ (&own (uninit (struct_item)))), (k @@ (int (size_t))), (ty_of_rty (&own (ty))); True)
      → ∃ () : Unit, (void); (i ◁ₗ ((item_ref.Entry k ty) @@ (item)))

  /- Specifications for function [test_item_modify_entry]. -/
  def type_of_test_item_modify_entry : loc × (item_ref GF) × Int → FnParams GF :=
    fn(∀ (i, x, k) : loc × (item_ref GF) × Int; (i @@ (&own (x @@ (item)))), (k @@ (int (size_t))); True)
      → ∃ () : Unit, (ty_of_rty (int (size_t))); (i ◁ₗ (ty_of_rty (item)))
end spec
end RefinedCExamples.examples.simple_union.generated_spec
