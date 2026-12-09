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
namespace RefinedCExamples.examples.tests.generated_proof_test_fn_params

/- Generated from [examples/tests.c]. -/
section proof_test_fn_params
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [test_fn_params]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_test_fn_params  :
    ⊢ typed_function (GF := GF) impl_test_fn_params (type_of_test_fn_params ) := by
    start_function "test_fn_params" (spec) => arg_f
    prepare_parameters (spec)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "test_fn_params" ["#0"]
end proof_test_fn_params
end RefinedCExamples.examples.tests.generated_proof_test_fn_params
