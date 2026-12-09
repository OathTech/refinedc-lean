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
namespace RefinedCExamples.examples.tests.generated_proof_test_not_ptr

/- Generated from [examples/tests.c]. -/
section proof_test_not_ptr
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [test_not_ptr]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_test_not_ptr  :
    ⊢ typed_function (GF := GF) impl_test_not_ptr (type_of_test_not_ptr ) := by
    start_function "test_not_ptr" ([]) => local_i local_p local_pi
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "test_not_ptr" ["#0"]
end proof_test_not_ptr
end RefinedCExamples.examples.tests.generated_proof_test_not_ptr
