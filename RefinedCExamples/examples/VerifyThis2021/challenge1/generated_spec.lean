import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.VerifyThis2021.challenge1.generated_code
import RefinedCExamples.examples.VerifyThis2021.challenge1.challenge1_lemmas
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.VerifyThis2021.challenge1.generated_code
open RefinedCExamples.examples.VerifyThis2021.challenge1.challenge1_lemmas
namespace RefinedCExamples.examples.VerifyThis2021.challenge1.generated_spec

/- Generated from [examples/VerifyThis2021/challenge1.c]. -/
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

  /- Specifications for function [next]. -/
  def type_of_next : (List Int) × loc → FnParams GF :=
    fn(∀ (A, p) : (List Int) × loc; (p @@ (&own (array (i32) (A at_type int i32)))), ((A.length) @@ (int (i32))); ⌜0 < A.length⌝)
      → ∃ (Aret, b) : (List Int) × Bool, (b @@ (builtin_boolean)); (p ◁ₗ (array (i32) (Aret at_type int i32))) ∗ ⌜next_perm A (bif b then (some Aret) else none)⌝ ∗ ⌜bif b then True else A = Aret⌝ ∗ ⌜List.Perm A Aret⌝

  /- Specifications for function [list_new]. -/
  def type_of_list_new : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, (([]) @@ (list_t)); True

  /- Specifications for function [list_snoc]. -/
  def type_of_list_snoc : loc × (List (RefinedType GF)) × (RefinedType GF) → FnParams GF :=
    fn(∀ (p, l, ty) : loc × (List (RefinedType GF)) × (RefinedType GF); (p @@ (&own (l @@ (list_t)))), (ty_of_rty (&own (ty))); True)
      → ∃ () : Unit, (void); (p ◁ₗ ((l ++ [ty]) @@ (list_t)))

  /- Specifications for function [sort]. -/
  def type_of_sort : loc × (List Int) → FnParams GF :=
    fn(∀ (p, A) : loc × (List Int); (p @@ (&own (array (i32) (A at_type int i32)))), ((A.length) @@ (int (i32))); True)
      → ∃ Asorted : (List Int), (void); ⌜List.Perm Asorted A⌝ ∗ ⌜Sorted (· ≤ ·) Asorted⌝ ∗ (p ◁ₗ (array (i32) (Asorted at_type int i32)))

  /- Specifications for function [copy_array]. -/
  def type_of_copy_array : loc × (List Int) → FnParams GF :=
    fn(∀ (p, A) : loc × (List Int); (p @@ (&own (array (i32) (A at_type int i32)))), ((A.length) @@ (int (i32))); True)
      → ∃ () : Unit, (ty_of_rty (&own (array (i32) (A at_type int i32)))); (p ◁ₗ (array (i32) (A at_type int i32)))

  /- Specifications for function [permut]. -/
  def type_of_permut : loc × (List Int) → FnParams GF :=
    fn(∀ (p, A) : loc × (List Int); (p @@ (&own (array (i32) (A at_type int i32)))), ((A.length) @@ (int (i32))); True)
      → ∃ ps : (List (List Int)), ((ps.map (fun p => array (GF := GF) i32 (p at_type int i32))) @@ (list_t)); ⌜∀ i p1 p2, ps[i]? = some p1 → ps[i + 1]? = some p2 → next_perm p1 (some p2)⌝ ∗ ⌜∀ p, ps.getLast? = some p → next_perm p none⌝ ∗ ⌜∀ A', 0 < A.length → List.Perm A A' → A' ∈ ps⌝ ∗ ⌜ps.Nodup⌝
end spec

hint_opaque list_t_rec : typeclass_instances
hint_opaque list_t : typeclass_instances
end RefinedCExamples.examples.VerifyThis2021.challenge1.generated_spec
