import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.tutorial.t03_list.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.tutorial.t03_list.generated_code
namespace RefinedCExamples.tutorial.t03_list.generated_spec

/- Generated from [tutorial/t03_list.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Inlined code. -/

  def talloc_initialized : IProp GF := initialized "allocator_state" ()

  /- Definition of type [list_t]. -/
  def list_t_rec : ((List (RefinedType GF)) → RefinedType GF) → ((List (RefinedType GF)) → RefinedType GF) := (fun _self l =>
    ((maybe2_cons l) @@ (optionalO (fun patt__ =>
      let ty := patt__.1;
      let l := patt__.2;
      ty_of_rty (&own (
        struct struct_list [
          (ty_of_rty (&own (ty))) ,
          (_self (l))
        ]
      ))
    ) (null)))
  )
  hint_opaque list_t_rec : typeclass_instances

  @[li_instance] instance list_t_rec_le : TypeMono (GF := GF) list_t_rec := by solve_type_proper

  def list_t : RType GF ((List (RefinedType GF))) := {
    rty r__ := list_t_rec (type_fixpoint list_t_rec) r__
  }

  rc_omit_unused [GlobalG GF] in
  theorem list_t_unfold (l : (List (RefinedType GF))):
    TypeEquiv (GF := GF) (l @@ list_t) (
      ((maybe2_cons l) @@ (optionalO (fun patt__ =>
        let ty := patt__.1;
        let l := patt__.2;
        ty_of_rty (&own (
          struct struct_list [
            (ty_of_rty (&own (ty))) ,
            (l @@ list_t)
          ]
        ))
      ) (null)))
    )
  := by apply (type_fixpoint_unfold2 list_t_rec l)

  @[reducible] def list_t_simplify_hyp_place_inst_generated (l : (List (RefinedType GF))) :=
    [instance simplify_hyp_place_eq _ _ (list_t_unfold (GF := GF) l) with 100]
  attribute [instance 1001 - 0, li_instance] list_t_simplify_hyp_place_inst_generated
  @[reducible] def list_t_simplify_goal_place_inst_generated (l : (List (RefinedType GF))) :=
    [instance simplify_goal_place_eq _ _ (list_t_unfold (GF := GF) l) with 100]
  attribute [instance 1001 - 0, li_instance] list_t_simplify_goal_place_inst_generated

  @[reducible] def list_t_simplify_hyp_val_inst_generated (l : (List (RefinedType GF))) :=
    [instance simplify_hyp_val_eq _ _ (list_t_unfold (GF := GF) l) with 100]
  attribute [instance 1001 - 0, li_instance] list_t_simplify_hyp_val_inst_generated
  @[reducible] def list_t_simplify_goal_val_inst_generated (l : (List (RefinedType GF))) :=
    [instance simplify_goal_val_eq _ _ (list_t_unfold (GF := GF) l) with 100]
  attribute [instance 1001 - 0, li_instance] list_t_simplify_goal_val_inst_generated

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

  /- Specifications for function [test]. -/
  def type_of_test : Unit → FnParams GF :=
    fn(∀ () : Unit; (talloc_initialized)) → ∃ () : Unit, (void); True

  /- Specifications for function [init]. -/
  def type_of_init : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, (([]) @@ (list_t)); True

  /- Specifications for function [is_empty]. -/
  def type_of_is_empty : loc × (List (RefinedType GF)) → FnParams GF :=
    fn(∀ (p, l) : loc × (List (RefinedType GF)); (p @@ (&own (l @@ (list_t)))); True)
      → ∃ () : Unit, ((decide (l = [])) @@ (builtin_boolean)); (p ◁ₗ (l @@ (list_t)))

  /- Specifications for function [push]. -/
  def type_of_push : (List (RefinedType GF)) × (RefinedType GF) → FnParams GF :=
    fn(∀ (l, ty) : (List (RefinedType GF)) × (RefinedType GF); (l @@ (list_t)), (ty_of_rty (&own (ty))); (talloc_initialized))
      → ∃ () : Unit, ((ty :: l) @@ (list_t)); True

  /- Specifications for function [pop]. -/
  def type_of_pop : (List (RefinedType GF)) × loc → FnParams GF :=
    fn(∀ (l, p) : (List (RefinedType GF)) × loc; (p @@ (&own (l @@ (list_t)))); (talloc_initialized))
      → ∃ () : Unit, ((maybe2_cons l) @@ (optionalO (fun patt__ =>
        let ty := patt__.1;
        let _l := patt__.2;
        ty_of_rty (&own (ty)) ) null)); (p ◁ₗ ((l.tail) @@ (list_t)))

  /- Specifications for function [reverse]. -/
  def type_of_reverse : (List (RefinedType GF)) → FnParams GF :=
    fn(∀ l : (List (RefinedType GF)); (l @@ (list_t)); True)
      → ∃ () : Unit, ((l.reverse) @@ (list_t)); True

  /- Specifications for function [length]. -/
  def type_of_length : loc × (List (RefinedType GF)) → FnParams GF :=
    fn(∀ (p, l) : loc × (List (RefinedType GF)); (p @@ (&own (l @@ (list_t)))); ⌜l.length ≤ max_int size_t⌝)
      → ∃ () : Unit, ((l.length) @@ (int (size_t))); (p ◁ₗ (l @@ (list_t)))

  /- Specifications for function [length_val_rec]. -/
  def type_of_length_val_rec : val × (List (RefinedType GF)) → FnParams GF :=
    fn(∀ (v, l) : val × (List (RefinedType GF)); (at_value (v) (l @@ (list_t))); ⌜l.length ≤ max_int size_t⌝)
      → ∃ () : Unit, ((l.length) @@ (int (size_t))); (v ◁ᵥ (l @@ (list_t)))

  /- Specifications for function [length_val]. -/
  def type_of_length_val : val × (List (RefinedType GF)) → FnParams GF :=
    fn(∀ (v, l) : val × (List (RefinedType GF)); (at_value (v) (l @@ (list_t))); ⌜l.length ≤ max_int size_t⌝)
      → ∃ () : Unit, ((l.length) @@ (int (size_t))); (v ◁ᵥ (l @@ (list_t)))

  /- Specifications for function [append]. -/
  def type_of_append : loc × (List (RefinedType GF)) × (List (RefinedType GF)) → FnParams GF :=
    fn(∀ (p, l1, l2) : loc × (List (RefinedType GF)) × (List (RefinedType GF)); (p @@ (&own (l1 @@ (list_t)))), (l2 @@ (list_t)); True)
      → ∃ () : Unit, (void); (p ◁ₗ ((l1 ++ l2) @@ (list_t)))

  /- Specifications for function [member]. -/
  def type_of_member : (List Int) × loc × Int → FnParams GF :=
    fn(∀ (l, p, n) : (List Int) × loc × Int; (p @@ (&own ((l at_type int size_t) @@ (list_t)))), (n @@ (int (size_t))); True)
      → ∃ b : Bool, (b @@ (builtin_boolean)); (p ◁ₗ ((l at_type int size_t) @@ (list_t))) ∗ ⌜b ↔ n ∈ l⌝

  /- Specifications for function [rev_append]. -/
  def type_of_rev_append : loc × (List (RefinedType GF)) × (List (RefinedType GF)) → FnParams GF :=
    fn(∀ (p, l1, l2) : loc × (List (RefinedType GF)) × (List (RefinedType GF)); (l1 @@ (list_t)), (p @@ (&own (l2 @@ (list_t)))); True)
      → ∃ () : Unit, (void); (p ◁ₗ ((l1.reverse ++ l2) @@ (list_t)))
end spec

hint_opaque list_t_rec : typeclass_instances
hint_opaque list_t : typeclass_instances
end RefinedCExamples.tutorial.t03_list.generated_spec
