import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.VerifyThis2021.challenge2.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.VerifyThis2021.challenge2.defs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.VerifyThis2021.challenge2.generated_code
open RefinedCExamples.examples.VerifyThis2021.challenge2.defs
namespace RefinedCExamples.examples.VerifyThis2021.challenge2.generated_spec

/- Generated from [examples/VerifyThis2021/challenge2.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Definition of type [tree_t]. -/
  def tree_t_rec : ((tree Int) → RefinedType GF) → ((tree Int) → RefinedType GF) := (fun _self t =>
    ((node_data t) @@ (optionalO (fun patt__ =>
      let l := patt__.1;
      let k := patt__.2.1;
      let r := patt__.2.2;
      ty_of_rty (&own (
        struct struct_Node [
          (k @@ (int (i32))) ,
          (_self (l)) ,
          (_self (r))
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
          struct struct_Node [
            (k @@ (int (i32))) ,
            (l @@ tree_t) ,
            (r @@ tree_t)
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

  /- Definition of type [list_t]. -/
  def list_t_rec : ((List Int) → RefinedType GF) → ((List Int) → RefinedType GF) := (fun _self l =>
    ((maybe2_cons l) @@ (optionalO (fun patt__ =>
      let k := patt__.1;
      let l := patt__.2;
      ty_of_rty (&own (struct (struct_Node) [ k @@ (int (i32)) , uninit (void*) , _self (l) ]))
    ) null))
  )
  hint_opaque list_t_rec : typeclass_instances

  @[li_instance] instance list_t_rec_le : TypeMono (GF := GF) list_t_rec := by solve_type_proper

  def list_t : RType GF ((List Int)) := {
    rty r__ := list_t_rec (type_fixpoint list_t_rec) r__
  }

  rc_omit_unused [GlobalG GF] in
  theorem list_t_unfold (l : (List Int)):
    TypeEquiv (GF := GF) (l @@ list_t) (
      ((maybe2_cons l) @@ (optionalO (fun patt__ =>
        let k := patt__.1;
        let l := patt__.2;
        ty_of_rty (&own (struct (struct_Node) [ k @@ (int (i32)) , uninit (void*) , l @@ list_t ]))
      ) null))
    )
  := by apply (type_fixpoint_unfold2 list_t_rec l)

  @[reducible] def list_t_simplify_hyp_place_inst_generated (l : (List Int)) :=
    [instance simplify_hyp_place_eq _ _ (list_t_unfold (GF := GF) l) with 100]
  attribute [instance 1001 - 0, li_instance] list_t_simplify_hyp_place_inst_generated
  @[reducible] def list_t_simplify_goal_place_inst_generated (l : (List Int)) :=
    [instance simplify_goal_place_eq _ _ (list_t_unfold (GF := GF) l) with 100]
  attribute [instance 1001 - 0, li_instance] list_t_simplify_goal_place_inst_generated

  @[reducible] def list_t_simplify_hyp_val_inst_generated (l : (List Int)) :=
    [instance simplify_hyp_val_eq _ _ (list_t_unfold (GF := GF) l) with 100]
  attribute [instance 1001 - 0, li_instance] list_t_simplify_hyp_val_inst_generated
  @[reducible] def list_t_simplify_goal_val_inst_generated (l : (List Int)) :=
    [instance simplify_goal_val_eq _ _ (list_t_unfold (GF := GF) l) with 100]
  attribute [instance 1001 - 0, li_instance] list_t_simplify_goal_val_inst_generated

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [size_rec]. -/
  def type_of_size_rec : val × (List Int) → FnParams GF :=
    fn(∀ (v, l) : val × (List Int); (at_value (v) (l @@ (list_t))); ⌜l.length ≤ max_int size_t⌝)
      → ∃ () : Unit, ((l.length) @@ (int (size_t))); (v ◁ᵥ (l @@ (list_t)))

  /- Specifications for function [size_iter]. -/
  def type_of_size_iter : val × (List Int) → FnParams GF :=
    fn(∀ (v, l) : val × (List Int); (at_value (v) (l @@ (list_t))); ⌜l.length ≤ max_int size_t⌝)
      → ∃ () : Unit, ((l.length) @@ (int (size_t))); (v ◁ᵥ (l @@ (list_t)))

  /- Specifications for function [dll_to_bst_rec]. -/
  def type_of_dll_to_bst_rec : (List Int) × loc × Nat → FnParams GF :=
    fn(∀ (l, p, n) : (List Int) × loc × Nat; (l @@ (list_t)), (p @@ (&own (uninit (void*)))), (n @@ (int (size_t))); ⌜n ≤ l.length⌝)
      → ∃ (t, l_rest) : (tree Int) × (List Int), (t @@ (tree_t)); (p ◁ₗ (l_rest @@ (list_t))) ∗ ⌜list_tree_eq_aux n l t l_rest⌝

  /- Specifications for function [dll_to_bst]. -/
  def type_of_dll_to_bst : (List Int) → FnParams GF :=
    fn(∀ l : (List Int); (l @@ (list_t)); ⌜l.length ≤ max_int size_t⌝)
      → ∃ t : (tree Int), (t @@ (tree_t)); ⌜list_tree_eq l t⌝
end spec

hint_opaque tree_t_rec : typeclass_instances
hint_opaque tree_t : typeclass_instances
hint_opaque list_t_rec : typeclass_instances
hint_opaque list_t : typeclass_instances
end RefinedCExamples.examples.VerifyThis2021.challenge2.generated_spec
