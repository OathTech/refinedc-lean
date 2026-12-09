import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.tests.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.tests.generated_code
namespace RefinedCExamples.examples.tests.generated_spec

/- Generated from [examples/tests.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Inlined code. -/

   inductive tree (A : Type) : Type where | leaf : tree A | node : tree A → A → tree A → tree A

   def node_data {A : Type} (t : tree A) : Option (tree A × A × tree A) :=
     match t with
     | .leaf       => none
     | .node l v r => some (l, v, r)

  /- Definition of type [tree_t]. -/
  def tree_t_rec : ((tree Int) → RefinedType GF) → ((tree Int) → RefinedType GF) := (fun _self t =>
    ((node_data t) @@ (optionalO (fun patt__ =>
      let l := patt__.1;
      let k := patt__.2.1;
      let r := patt__.2.2;
      ty_of_rty (&own (
        struct struct_node [
          (k @@ (int (i32))) ,
          (array (void*) [ _self (l), _self (r) ])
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
          struct struct_node [
            (k @@ (int (i32))) ,
            (array (void*) [ l @@ tree_t, r @@ tree_t ])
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

  /- Definition of type [test2]. -/
  def test2_rec : (Unit × Int × Int → RefinedType GF) → (Unit × Int × Int → RefinedType GF) := (fun _self patt__ =>
    let _x := patt__.1;
    let z := patt__.2.1;
    let n := patt__.2.2;
    struct struct_test2 [
      (z @@ (int (i32))) ,
      (ty_of_rty (&own (ty_of_rty (tyexists (fun rfmt__ => _self (rfmt__, (n), (z)))))))
    ]
  )
  hint_opaque test2_rec : typeclass_instances

  @[li_instance] instance test2_rec_le : TypeMono (GF := GF) test2_rec := by solve_type_proper

  def test2 (z : Int) (n : Int) : RType GF (Unit) := {
    rty r__ := test2_rec (type_fixpoint test2_rec) (r__, z, n)
  }

  rc_omit_unused [GlobalG GF] in
  theorem test2_unfold (z : Int) (n : Int) (_x : Unit):
    TypeEquiv (GF := GF) (_x @@ test2 z n) (
      struct struct_test2 [
        (z @@ (int (i32))) ,
        (ty_of_rty (&own (ty_of_rty (tyexists (fun rfmt__ => rfmt__ @@ test2 (n) (z))))))
      ]
    )
  := by apply (type_fixpoint_unfold2 test2_rec (_x, z, n))

  @[reducible] def test2_simplify_hyp_place_inst_generated (z : Int) (n : Int) (_x : Unit) :=
    [instance simplify_hyp_place_eq _ _ (test2_unfold (GF := GF) (z : Int) (n : Int) _x) with 100]
  attribute [instance 1001 - 0, li_instance] test2_simplify_hyp_place_inst_generated
  @[reducible] def test2_simplify_goal_place_inst_generated (z : Int) (n : Int) (_x : Unit) :=
    [instance simplify_goal_place_eq _ _ (test2_unfold (GF := GF) (z : Int) (n : Int) _x) with 100]
  attribute [instance 1001 - 0, li_instance] test2_simplify_goal_place_inst_generated

  @[reducible] def test2_simplify_hyp_val_inst_generated (z : Int) (n : Int) (_x : Unit) :=
    [instance simplify_hyp_val_eq _ _ (test2_unfold (GF := GF) (z : Int) (n : Int) _x) with 100]
  attribute [instance 1001 - 0, li_instance] test2_simplify_hyp_val_inst_generated
  @[reducible] def test2_simplify_goal_val_inst_generated (z : Int) (n : Int) (_x : Unit) :=
    [instance simplify_goal_val_eq _ _ (test2_unfold (GF := GF) (z : Int) (n : Int) _x) with 100]
  attribute [instance 1001 - 0, li_instance] test2_simplify_goal_val_inst_generated

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [safe_exit]. -/
  def type_of_safe_exit : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, (void); ⌜False⌝

  /- Specifications for function [test1]. -/
  def type_of_test1 : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, (void); True

  /- Specifications for function [return1]. -/
  def type_of_return1 : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, ((1) @@ (int (i32))); True

  /- Specifications for function [unreachable]. -/
  def type_of_unreachable : Unit → FnParams GF :=
    fn(∀ () : Unit; ⌜False⌝) → ∃ () : Unit, (void); True

  /- Specifications for function [test_ternary]. -/
  def type_of_test_ternary : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, (void); True

  /- Specifications for function [test_assume]. -/
  def type_of_test_assume : Unit → FnParams GF :=
    fn(∀ () : Unit; ⌜True⌝) → ∃ () : Unit, (void); True

  /- Specifications for function [test_bits]. -/
  def type_of_test_bits : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, (void); True

  /- Specifications for function [test_comma]. -/
  def type_of_test_comma : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, ((0) @@ (int (i32))); True

  /- Specifications for function [inline_global2]. -/
  def type_of_inline_global2 : Unit → FnParams GF :=
    fn(∀ () : Unit; (initialized "global" ()))
      → ∃ () : Unit, ((1) @@ (int (i32))); True

  /- Specifications for function [test_logical]. -/
  def type_of_test_logical : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, (void); True

  /- Specifications for function [test_not_ptr]. -/
  def type_of_test_not_ptr : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, (void); True

  /- Specifications for function [main]. -/
  def type_of_main : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, ((0) @@ (int (i32))); True

  /- Specifications for function [test_struct_return]. -/
  def type_of_test_struct_return : Unit → FnParams GF :=
    fn(∀ () : Unit; True)
      → ∃ n : Int, (struct (struct_test) [ n @@ (int (i32)) ]); ⌜n = 1⌝

  /- Specifications for function [test_fn_params]. -/
  def type_of_test_fn_params : (Unit → FnParams GF) → FnParams GF :=
    fn(∀ spec : (Unit → FnParams GF); (ty_of_rty (function_ptr (spec))); True)
      → ∃ () : Unit, (ty_of_rty (function_ptr (spec))); True

  /- Specifications for function [test_struct2]. -/
  def type_of_test_struct2 : Int × Int → FnParams GF :=
    fn(∀ (z, n) : Int × Int; (ty_of_rty (test2 (z) (n))); True)
      → ∃ () : Unit, (z @@ (int (i32))); True

  /- Specifications for function [test_reduce]. -/
  def type_of_test_reduce : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, ((0xf1) @@ (int (i32))); True

  /- Specifications for function [test_conditional_annot]. -/
  def type_of_test_conditional_annot : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, ((0) @@ (int (i32))); True

  /- Specifications for function [test_rc_assert]. -/
  def type_of_test_rc_assert : Int → FnParams GF :=
    fn(∀ i : Int; (i @@ (int (i32))); True)
      → ∃ () : Unit, (i @@ (int (i32))); True

  /- Specifications for function [test_manual_exist_arg]. -/
  def type_of_test_manual_exist_arg : (lvar "k" Int) → FnParams GF :=
    fn(∀ i : (lvar "k" Int); ((@HMul.hMul Int Int Int _ i 5) @@ (int (i32))); True)
      → ∃ () : Unit, (void); True

  /- Specifications for function [test_manual_exist_arg_client]. -/
  def type_of_test_manual_exist_arg_client : Unit → FnParams GF :=
    fn(∀ () : Unit; ⌜True⌝) → ∃ () : Unit, (void); True

  /- Specifications for function [context_noop]. -/
  def type_of_context_noop  (A : Type) : (lvar "tyl" (A → RefinedType GF)) × A × loc → FnParams GF :=
    fn(∀ (ty, a, l) : (lvar "tyl" (A → RefinedType GF)) × A × loc; (l @@ (&own (ty a))); True)
      → ∃ () : Unit, (void); (l ◁ₗ (ty a))

  /- Specifications for function [context_caller]. -/
  def type_of_context_caller : Unit → FnParams GF :=
    fn(∀ () : Unit; ⌜True⌝) → ∃ () : Unit, (void); True

  /- Specifications for function [test_hof]. -/
  def type_of_test_hof : Unit → FnParams GF :=
    fn(∀ () : Unit; (ty_of_rty (function_ptr (fn(∀ (l1, l2, n1, n2) : (loc × loc × Int × Int); l1 @@ &own (n1 @@ int i32), l2 @@ &own (n2 @@ int i32); True) → ∃ nr : Int, l1 @@ &own (place l1); l1 ◁ₗ nr @@ int i32 ∗ l2 ◁ₗ n2 @@ int i32))); True)
      → ∃ () : Unit, (void); True

  /- Specifications for function [test_f]. -/
  def type_of_test_f : loc × Int × loc → FnParams GF :=
    fn(∀ (l1, n, l2) : loc × Int × loc; (l1 @@ (&own (n @@ (int (i32))))), (l2 @@ (&own (place (l2)))); True)
      → ∃ () : Unit, (l1 @@ (&own ((1) @@ (int (i32))))); True

  /- Specifications for function [test_hof_client]. -/
  def type_of_test_hof_client : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, (void); ⌜True⌝

  /- Specifications for function [test_case_printing]. -/
  def type_of_test_case_printing : Int × Int × (Option Int) → FnParams GF :=
    fn(∀ (n, m, o) : Int × Int × (Option Int); (n @@ (int (i32))), (m @@ (int (i32))), ((m = 1) @@ (optional (ty_of_rty (&own (ty_of_rty (int (i32))))) (null))), (o @@ (optionalO (fun x =>
        ty_of_rty (&own (x @@ (int (i32)))) ) (null))); True)
      → ∃ () : Unit, (void); True
end spec

hint_opaque tree_t_rec : typeclass_instances
hint_opaque tree_t : typeclass_instances
hint_opaque test2_rec : typeclass_instances
hint_opaque test2 : typeclass_instances
end RefinedCExamples.examples.tests.generated_spec
