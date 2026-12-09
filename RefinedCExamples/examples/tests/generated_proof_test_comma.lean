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
namespace RefinedCExamples.examples.tests.generated_proof_test_comma

/- Generated from [examples/tests.c]. -/
section proof_test_comma
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [test_comma]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_test_comma  :
    ⊢ typed_function (GF := GF) impl_test_comma (type_of_test_comma ) := by
    start_function "test_comma" ([]) => local_x
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "test_comma" ["#0"]
end proof_test_comma
end RefinedCExamples.examples.tests.generated_proof_test_comma
