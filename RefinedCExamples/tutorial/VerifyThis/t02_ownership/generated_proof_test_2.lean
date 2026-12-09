import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.VerifyThis.t02_ownership.generated_code
import RefinedCExamples.tutorial.VerifyThis.t02_ownership.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.VerifyThis.t02_ownership.generated_code RefinedCExamples.tutorial.VerifyThis.t02_ownership.generated_spec
namespace RefinedCExamples.tutorial.VerifyThis.t02_ownership.generated_proof_test_2

/- Generated from [tutorial/VerifyThis/t02_ownership.c]. -/
section proof_test_2
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [test_2]. -/
  theorem type_test_2 (global_append_2 global_talloc : loc)  :
    ⊢ global_append_2 ◁ᵥ global_append_2 @@ function_ptr type_of_append_2 -∗
    global_talloc ◁ᵥ global_talloc @@ function_ptr type_of_talloc -∗
    typed_function (GF := GF) (impl_test_2 global_append_2 global_talloc) (type_of_test_2 ) := by
    start_function "test_2" ([]) => local_node1 local_node2
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "test_2" ["#0"]
end proof_test_2
end RefinedCExamples.tutorial.VerifyThis.t02_ownership.generated_proof_test_2
