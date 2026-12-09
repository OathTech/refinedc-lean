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
namespace RefinedCExamples.examples.tests.generated_proof_test_assume

/- Generated from [examples/tests.c]. -/
section proof_test_assume
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [test_assume]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_test_assume (global_safe_exit : loc)  :
    ⊢ global_safe_exit ◁ᵥ global_safe_exit @@ function_ptr type_of_safe_exit -∗
    typed_function (GF := GF) (impl_test_assume global_safe_exit) (type_of_test_assume ) := by
    start_function "test_assume" ([])
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "test_assume" ["#0"]
end proof_test_assume
end RefinedCExamples.examples.tests.generated_proof_test_assume
