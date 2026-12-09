import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.quicksort_solution.generated_code
import RefinedCExamples.tutorial.quicksort_solution.generated_spec
import RefinedCExamples.tutorial.quicksort_solution.list_proofs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.quicksort_solution.generated_code RefinedCExamples.tutorial.quicksort_solution.generated_spec
open RefinedCExamples.tutorial.quicksort_solution.list_proofs
namespace RefinedCExamples.tutorial.quicksort_solution.generated_proof_quicksort

/- Generated from [tutorial/quicksort_solution.c]. -/
section proof_quicksort
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [quicksort]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_quicksort (global_append global_partition global_quicksort : loc)  :
    ⊢ global_append ◁ᵥ global_append @@ function_ptr type_of_append -∗
    global_partition ◁ᵥ global_partition @@ function_ptr type_of_partition -∗
    global_quicksort ◁ᵥ global_quicksort @@ function_ptr type_of_quicksort -∗
    typed_function (GF := GF) (impl_quicksort global_append global_partition global_quicksort) (type_of_quicksort ) := by
    start_function "quicksort" ([list_l l]) => arg_l local_pivot local_higher
    prepare_parameters (list_l l)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "quicksort" ["#0"] [
      (liAllGoals (liTry (liApply List.Perm.trans; rotate_left; liApply List.Perm.append <;> done))),
      (liAllGoals (liTry (liApply filter_permutation; intro x; lia))),
      (liAllGoals (liTry (liApply sorted_append_middle_el; liAllGoals (liTry done)))),
      (liAllGoals (liTry (liExact (fun (a b c : Int) => @Int.le_trans a b c)))),
      (liAllGoals (liTry (liExact List.IsChain.nil))),
      (liAllGoals (liTry (liApply Forall_perm_filter; liAllGoals done))),
      (liAllGoals (liRefine Forall_perm_filter_mono _ _ _ _ (by assumption) ?_; intro x hx; lia)),
    ]
end proof_quicksort
end RefinedCExamples.tutorial.quicksort_solution.generated_proof_quicksort
