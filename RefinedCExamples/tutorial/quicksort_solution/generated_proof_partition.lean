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
namespace RefinedCExamples.tutorial.quicksort_solution.generated_proof_partition

/- Generated from [tutorial/quicksort_solution.c]. -/
section proof_partition
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [partition]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_partition (global_partition : loc)  :
    ⊢ global_partition ◁ᵥ global_partition @@ function_ptr type_of_partition -∗
    typed_function (GF := GF) (impl_partition global_partition) (type_of_partition ) := by
    start_function "partition" ([[p xs] z]) => arg_l arg_pivot local_rest local_head
    prepare_parameters (p xs z)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "partition" ["#0"] [
      (liAllGoals (liTry (liRw [List.filter_cons]; solve_goal))),
    ]
end proof_partition
end RefinedCExamples.tutorial.quicksort_solution.generated_proof_partition
