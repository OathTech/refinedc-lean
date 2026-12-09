import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.binary_search.generated_code
import RefinedCExamples.examples.binary_search.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.Typing.Malloc
import RefinedCExamples.examples.binary_search.binary_search_extra
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.binary_search.generated_code RefinedCExamples.examples.binary_search.generated_spec
open RefinedCExamples.examples.binary_search.binary_search_extra
namespace RefinedCExamples.examples.binary_search.generated_proof_test

/- Generated from [examples/binary_search.c]. -/
section proof_test
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [test]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_test (global_binary_search global_compare_int global_free global_xmalloc : loc)  :
    ⊢ global_binary_search ◁ᵥ global_binary_search @@ function_ptr type_of_binary_search -∗
    global_compare_int ◁ᵥ global_compare_int @@ function_ptr type_of_compare_int -∗
    global_free ◁ᵥ global_free @@ function_ptr type_of_free -∗
    global_xmalloc ◁ᵥ global_xmalloc @@ function_ptr type_of_xmalloc -∗
    typed_function (GF := GF) (impl_test global_binary_search global_compare_int global_free global_xmalloc) (type_of_test ) := by
    start_function "test" ([]) => local_res local_ptrs local_needle
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "test" ["#0"] [
      (liAllGoals (liTry (liRepeat liConstructor; liLia; liAllGoals done))),
      (liAllGoals (liTry (liExact inferInstance))),
      (liAllGoals (liTry (do 4 (destruct x'; [ naive_solver liLia |]); exfalso; liApply (H0 3) => //; liLia; liAllGoals done))),
    ]
end proof_test
end RefinedCExamples.examples.binary_search.generated_proof_test
