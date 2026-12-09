import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.reverse.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.reverse.generated_code
namespace RefinedCExamples.examples.reverse.generated_spec

/- Generated from [examples/reverse.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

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
    ) null))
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
      ) null))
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

  /- Specifications for function [init]. -/
  def type_of_init : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, (([]) @@ (list_t)); True

  /- Specifications for function [push]. -/
  def type_of_push : (List (RefinedType GF)) × (RefinedType GF) → FnParams GF :=
    fn(∀ (l, ty) : (List (RefinedType GF)) × (RefinedType GF); (l @@ (list_t)), (ty_of_rty (&own (ty))), (ty_of_rty (&own (uninit (struct_list)))); True)
      → ∃ () : Unit, ((ty :: l) @@ (list_t)); True

  /- Specifications for function [pop]. -/
  def type_of_pop : (List (RefinedType GF)) × loc → FnParams GF :=
    fn(∀ (l, p) : (List (RefinedType GF)) × loc; (p @@ (&own ((l) @@ (list_t)))); True)
      → ∃ () : Unit, ((maybe2_cons l) @@ (optionalO (fun patt__ =>
        let ty := patt__.1;
        let _l := patt__.2;
        ty_of_rty (&own (ty)) ) null)); (p ◁ₗ ((l.tail) @@ (list_t)))

  /- Specifications for function [member_rec]. -/
  def type_of_member_rec : (List Int) × loc × Int → FnParams GF :=
    fn(∀ (l, p, n) : (List Int) × loc × Int; (p @@ (&own ((l at_type int size_t) @@ (list_t)))), (n @@ (int (size_t))); True)
      → ∃ b : Bool, (b @@ (builtin_boolean)); (p ◁ₗ ((l at_type int size_t) @@ (list_t))) ∗ ⌜b ↔ n ∈ l⌝

  /- Specifications for function [member]. -/
  def type_of_member : (List Int) × loc × Int → FnParams GF :=
    fn(∀ (l, p, n) : (List Int) × loc × Int; (p @@ (&own ((l at_type int size_t) @@ (list_t)))), (n @@ (int (size_t))); True)
      → ∃ b : Bool, (b @@ (builtin_boolean)); (p ◁ₗ ((l at_type int size_t) @@ (list_t))) ∗ ⌜b ↔ n ∈ l⌝

  /- Specifications for function [test]. -/
  def type_of_test : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, (void); ⌜True⌝

  /- Specifications for function [reverse]. -/
  def type_of_reverse : (List (RefinedType GF)) → FnParams GF :=
    fn(∀ l : (List (RefinedType GF)); (l @@ (list_t)); True)
      → ∃ () : Unit, ((l.reverse) @@ (list_t)); True

  /- Specifications for function [forward]. -/
  def type_of_forward : (List (RefinedType GF)) → FnParams GF :=
    fn(∀ l : (List (RefinedType GF)); (l @@ (list_t)); True)
      → ∃ () : Unit, (l @@ (list_t)); True
end spec

hint_opaque list_t_rec : typeclass_instances
hint_opaque list_t : typeclass_instances
end RefinedCExamples.examples.reverse.generated_spec
