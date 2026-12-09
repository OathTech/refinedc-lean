import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.VerifyThis.t03_ownership_and_refinements.generated_code
import RefinedCExamples.tutorial.VerifyThis.t03_ownership_and_refinements.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.VerifyThis.t03_ownership_and_refinements.generated_code RefinedCExamples.tutorial.VerifyThis.t03_ownership_and_refinements.generated_spec
namespace RefinedCExamples.tutorial.VerifyThis.t03_ownership_and_refinements.generated_proof_test

/- Generated from [tutorial/VerifyThis/t03_ownership_and_refinements.c]. -/
section proof_test
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [test]. -/
  theorem type_test (global_append global_talloc : loc)  :
    ⊢ global_append ◁ᵥ global_append @@ function_ptr type_of_append -∗
    global_talloc ◁ᵥ global_talloc @@ function_ptr type_of_talloc -∗
    typed_function (GF := GF) (impl_test global_append global_talloc) (type_of_test ) := by
    start_function "test" ([]) => local_node1 local_node2
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "test" ["#0"]
end proof_test
end RefinedCExamples.tutorial.VerifyThis.t03_ownership_and_refinements.generated_proof_test
