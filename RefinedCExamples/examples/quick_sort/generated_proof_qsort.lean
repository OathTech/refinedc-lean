import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.quick_sort.generated_code
import RefinedCExamples.examples.quick_sort.generated_spec
import RefinedCExamples.examples.quick_sort.quick_sort_lemmas
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.quick_sort.generated_code RefinedCExamples.examples.quick_sort.generated_spec
open RefinedCExamples.examples.quick_sort.quick_sort_lemmas
namespace RefinedCExamples.examples.quick_sort.generated_proof_qsort

/- Generated from [examples/quick_sort.c]. -/
section proof_qsort
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [qsort]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_qsort (global_partition global_qsort : loc)  :
    ⊢ global_partition ◁ᵥ global_partition @@ function_ptr type_of_partition -∗
    global_qsort ◁ᵥ global_qsort @@ function_ptr type_of_qsort -∗
    typed_function (GF := GF) (impl_qsort global_partition global_qsort) (type_of_qsort ) := by
    start_function "qsort" ([[[a es] lo] hi]) => arg_arr arg_lo arg_hi local_k
    prepare_parameters (a es lo hi)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "qsort" ["#0"] [
      (liAllGoals (liTry (solve_unchanged; liAllGoals done))),
      (liAllGoals (liTry (solve_length_by_perm; liAllGoals done))),
      (liAllGoals (liTry (solve_perm_by_trans; liAllGoals done))),
      sorted_nil,
      sorted_qsort,
    ]
end proof_qsort
end RefinedCExamples.examples.quick_sort.generated_proof_qsort
