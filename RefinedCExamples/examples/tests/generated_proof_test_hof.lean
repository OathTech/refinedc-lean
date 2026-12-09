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
namespace RefinedCExamples.examples.tests.generated_proof_test_hof

/- Generated from [examples/tests.c]. -/
section proof_test_hof
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [test_hof]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_test_hof  :
    ⊢ typed_function (GF := GF) impl_test_hof (type_of_test_hof ) := by
    start_function "test_hof" ([]) => arg_f local_n1 local_n2
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "test_hof" ["#0"]
end proof_test_hof
end RefinedCExamples.examples.tests.generated_proof_test_hof
