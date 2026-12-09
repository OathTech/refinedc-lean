import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.latch.generated_code
import RefinedCExamples.examples.latch.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.latch.generated_code RefinedCExamples.examples.latch.generated_spec
namespace RefinedCExamples.examples.latch.generated_proof_latch_wait

/- Generated from [examples/latch.c]. -/
section proof_latch_wait
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [latch_wait]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_latch_wait  :
    ⊢ typed_function (GF := GF) impl_latch_wait (type_of_latch_wait ) := by
    start_function "latch_wait" ([[p beta] P]) => arg_latch
    prepare_parameters (p beta P)
    split_blocks ((
      <[ "#1" := iprop(
        arg_latch ◁ₗ (p @@ (&frac{beta} (P @@ (latch))))
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "latch_wait" ["#0", "#1"]
end proof_latch_wait
end RefinedCExamples.examples.latch.generated_proof_latch_wait
