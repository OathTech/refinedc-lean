import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.container_of.generated_code
import RefinedCExamples.examples.container_of.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.container_of.generated_code RefinedCExamples.examples.container_of.generated_spec
namespace RefinedCExamples.examples.container_of.generated_proof_container_of_test

/- Generated from [examples/container_of.c]. -/
section proof_container_of_test
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [container_of_test]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_container_of_test  :
    ⊢ typed_function (GF := GF) impl_container_of_test (type_of_container_of_test ) := by
    start_function "container_of_test" ([]) => local_b local_t local_pt
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "container_of_test" ["#0"]
end proof_container_of_test
end RefinedCExamples.examples.container_of.generated_proof_container_of_test
