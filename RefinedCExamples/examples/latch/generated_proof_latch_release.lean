import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.latch.generated_code
import RefinedCExamples.examples.latch.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.latch.generated_code RefinedCExamples.examples.latch.generated_spec
namespace RefinedCExamples.examples.latch.generated_proof_latch_release

/- Generated from [examples/latch.c]. -/
section proof_latch_release
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [latch_release]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_latch_release  :
    ⊢ typed_function (GF := GF) impl_latch_release (type_of_latch_release ) := by
    start_function "latch_release" ([[p beta] P]) => arg_latch
    prepare_parameters (p beta P)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "latch_release" ["#0"]
end proof_latch_release
end RefinedCExamples.examples.latch.generated_proof_latch_release
