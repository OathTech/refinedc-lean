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
namespace RefinedCExamples.examples.tests.generated_proof_test_ternary

/- Generated from [examples/tests.c]. -/
section proof_test_ternary
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [test_ternary]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_test_ternary (global_return1 global_unreachable : loc)  :
    ⊢ global_return1 ◁ᵥ global_return1 @@ function_ptr type_of_return1 -∗
    global_unreachable ◁ᵥ global_unreachable @@ function_ptr type_of_unreachable -∗
    typed_function (GF := GF) (impl_test_ternary global_return1 global_unreachable) (type_of_test_ternary ) := by
    start_function "test_ternary" ([]) => local_local
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "test_ternary" ["#0"]
end proof_test_ternary
end RefinedCExamples.examples.tests.generated_proof_test_ternary
