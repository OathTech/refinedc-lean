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
namespace RefinedCExamples.tutorial.quicksort_solution.generated_proof_append

/- Generated from [tutorial/quicksort_solution.c]. -/
section proof_append
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [append]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_append (global_append : loc)  :
    ⊢ global_append ◁ᵥ global_append @@ function_ptr type_of_append -∗
    typed_function (GF := GF) (impl_append global_append) (type_of_append ) := by
    start_function "append" ([[p xs] ys]) => arg_l arg_k
    prepare_parameters (p xs ys)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "append" ["#0"]
end proof_append
end RefinedCExamples.tutorial.quicksort_solution.generated_proof_append
