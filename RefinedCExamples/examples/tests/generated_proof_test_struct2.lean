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
namespace RefinedCExamples.examples.tests.generated_proof_test_struct2

/- Generated from [examples/tests.c]. -/
section proof_test_struct2
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [test_struct2]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_test_struct2  :
    ⊢ typed_function (GF := GF) impl_test_struct2 (type_of_test_struct2 ) := by
    start_function "test_struct2" ([z n]) => arg_s
    prepare_parameters (z n)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "test_struct2" ["#0"]
end proof_test_struct2
end RefinedCExamples.examples.tests.generated_proof_test_struct2
