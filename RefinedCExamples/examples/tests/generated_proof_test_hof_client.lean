import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.tests.generated_code
import RefinedCExamples.examples.tests.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.tests.generated_code RefinedCExamples.examples.tests.generated_spec
namespace RefinedCExamples.examples.tests.generated_proof_test_hof_client

/- Generated from [examples/tests.c]. -/
section proof_test_hof_client
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [test_hof_client]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_test_hof_client (global_test_f global_test_hof : loc)  :
    ⊢ global_test_f ◁ᵥ global_test_f @@ function_ptr type_of_test_f -∗
    global_test_hof ◁ᵥ global_test_hof @@ function_ptr type_of_test_hof -∗
    typed_function (GF := GF) (impl_test_hof_client global_test_f global_test_hof) (type_of_test_hof_client ) := by
    start_function "test_hof_client" ([])
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "test_hof_client" ["#0"]
end proof_test_hof_client
end RefinedCExamples.examples.tests.generated_proof_test_hof_client
