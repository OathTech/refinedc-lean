import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.VerifyThis2021.challenge1.generated_code
import RefinedCExamples.examples.VerifyThis2021.challenge1.generated_spec
import RefinedCExamples.examples.VerifyThis2021.challenge1.challenge1_lemmas
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.VerifyThis2021.challenge1.generated_code RefinedCExamples.examples.VerifyThis2021.challenge1.generated_spec
open RefinedCExamples.examples.VerifyThis2021.challenge1.challenge1_lemmas
namespace RefinedCExamples.examples.VerifyThis2021.challenge1.generated_proof_permut

/- Generated from [examples/VerifyThis2021/challenge1.c]. -/
section proof_permut
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [permut]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_permut (global_copy_array global_list_new global_list_snoc global_next global_sort : loc)  :
    ⊢ global_copy_array ◁ᵥ global_copy_array @@ function_ptr type_of_copy_array -∗
    global_list_new ◁ᵥ global_list_new @@ function_ptr type_of_list_new -∗
    global_list_snoc ◁ᵥ global_list_snoc @@ function_ptr type_of_list_snoc -∗
    global_next ◁ᵥ global_next @@ function_ptr type_of_next -∗
    global_sort ◁ᵥ global_sort @@ function_ptr type_of_sort -∗
    typed_function (GF := GF) (impl_permut global_copy_array global_list_new global_list_snoc global_next global_sort) (type_of_permut ) := by
    start_function "permut" ([p A]) => arg_A arg_size local_copy local_l
    prepare_parameters (p A)
    split_blocks ((
      <[ "#2" := iprop(
        ∃ ps : List (List Int),
        ∃ Acur : List Int,
        arg_size ◁ₗ ((A.length) @@ (int (i32))) ∗
        local_copy ◁ₗ uninit void* ∗
        local_l ◁ₗ ((ps.map (fun p => array (GF := GF) i32 (p at_type int i32))) @@ (list_t)) ∗
        arg_A ◁ₗ (p @@ (&own (array (i32) (Acur at_type int i32)))) ∗
        ⌜∀ i p1 p2, ps[i]? = some p1 → ps[i + 1]? = some p2 → next_perm p1 (some p2)⌝ ∗
        ⌜ps.getLast? = some Acur⌝ ∗
        ⌜Acur.length = A.length⌝ ∗
        ⌜0 < A.length⌝ ∗
        ⌜∃ Ahead, ps.head? = some Ahead ∧ List.Perm Ahead A ∧ Sorted (· ≤ ·) Ahead⌝ ∗
        ⌜Acur.length = A.length⌝ ∗
        ⌜0 < A.length⌝
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "permut" ["#0", "#2"] [
      (liAllGoals (liTry (liApply List.Perm.length_eq; liAllGoals done))),
      (liAllGoals (liTry (destruct ps => //; simplify_eq/=; naive_solver; liAllGoals done))),
      (liAllGoals (liTry (liApply all_perms; liAllGoals done))),
      (liAllGoals (liTry (liApply perms_no_dup; liAllGoals done))),
      (liAllGoals (liTry (liApply List.getLast?_concat; liAllGoals done))),
      (liAllGoals (liTry (revert select (next_perm _ (Some _)) => /next_perm_implies_perm/Permutation_length; lia; liAllGoals done))),
      (liAllGoals (case_bool_decide; [case_bool_decide; [naive_solver |lia] | ])),
      (liAllGoals (revert select ([_] !! _ = _) => /list_lookup_singleton_Some[??]; subst)),
      (liAllGoals (case_bool_decide; [| lia]; simplify_eq)),
      (liAllGoals (have Heq : ps !! i = last ps by rewrite last_lookup; f_equal; lia)),
      (liAllGoals (rewrite ->Heq in *; by simplify_eq)),
    ]
end proof_permut
end RefinedCExamples.examples.VerifyThis2021.challenge1.generated_proof_permut
