import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.tutorial.VerifyThis.t02_ownership.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.tutorial.VerifyThis.t02_ownership.generated_code
namespace RefinedCExamples.tutorial.VerifyThis.t02_ownership.generated_spec

/- Generated from [tutorial/VerifyThis/t02_ownership.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Inlined code. -/

  def talloc_initialized : IProp GF := initialized "allocator_state" ()

  /- Definition of type [list_t]. -/
  def list_t_rec : (Unit → RefinedType GF) → (Unit → RefinedType GF) := (fun _self _x__ =>
    (ty_of_rty (optionalO (fun _ : Unit =>
      ty_of_rty (&own (
        struct struct_list_node [
          (ty_of_rty (int (i32))) ,
          (ty_of_rty (tyexists (fun rfmt__ => _self (rfmt__))))
        ]
      ))
    ) (null)))
  )
  hint_opaque list_t_rec : typeclass_instances

  @[li_instance] instance list_t_rec_le : TypeMono (GF := GF) list_t_rec := by solve_type_proper

  def list_t : RType GF (Unit) := {
    rty r__ := list_t_rec (type_fixpoint list_t_rec) r__
  }

  rc_omit_unused [GlobalG GF] in
  theorem list_t_unfold (_x__ : Unit):
    TypeEquiv (GF := GF) (_x__ @@ list_t) (
      (ty_of_rty (optionalO (fun _ : Unit =>
        ty_of_rty (&own (
          struct struct_list_node [
            (ty_of_rty (int (i32))) ,
            (ty_of_rty (tyexists (fun rfmt__ => rfmt__ @@ list_t)))
          ]
        ))
      ) (null)))
    )
  := by apply (type_fixpoint_unfold2 list_t_rec _x__)

  @[reducible] def list_t_simplify_hyp_place_inst_generated (_x__ : Unit) :=
    [instance simplify_hyp_place_eq _ _ (list_t_unfold (GF := GF) _x__) with 100]
  attribute [instance 1001 - 0, li_instance] list_t_simplify_hyp_place_inst_generated
  @[reducible] def list_t_simplify_goal_place_inst_generated (_x__ : Unit) :=
    [instance simplify_goal_place_eq _ _ (list_t_unfold (GF := GF) _x__) with 100]
  attribute [instance 1001 - 0, li_instance] list_t_simplify_goal_place_inst_generated

  @[reducible] def list_t_simplify_hyp_val_inst_generated (_x__ : Unit) :=
    [instance simplify_hyp_val_eq _ _ (list_t_unfold (GF := GF) _x__) with 100]
  attribute [instance 1001 - 0, li_instance] list_t_simplify_hyp_val_inst_generated
  @[reducible] def list_t_simplify_goal_val_inst_generated (_x__ : Unit) :=
    [instance simplify_goal_val_eq _ _ (list_t_unfold (GF := GF) _x__) with 100]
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

  /- Specifications for function [append]. -/
  def type_of_append : Unit → FnParams GF :=
    fn(∀ () : Unit; (ty_of_rty (&own (ty_of_rty (list_t)))), (ty_of_rty (list_t)); True)
      → ∃ () : Unit, (void); True

  /- Function [test] has been skipped. -/

  /- Specifications for function [append_2]. -/
  def type_of_append_2 : loc → FnParams GF :=
    fn(∀ p : loc; (p @@ (&own (ty_of_rty (list_t)))), (ty_of_rty (list_t)); True)
      → ∃ () : Unit, (void); (p ◁ₗ (ty_of_rty (list_t)))

  /- Specifications for function [test_2]. -/
  def type_of_test_2 : Unit → FnParams GF :=
    fn(∀ () : Unit; (talloc_initialized)) → ∃ () : Unit, (void); True
end spec

hint_opaque list_t_rec : typeclass_instances
hint_opaque list_t : typeclass_instances
end RefinedCExamples.tutorial.VerifyThis.t02_ownership.generated_spec
