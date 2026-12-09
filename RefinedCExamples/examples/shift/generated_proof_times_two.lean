import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.shift.generated_code
import RefinedCExamples.examples.shift.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.shift.generated_code RefinedCExamples.examples.shift.generated_spec
namespace RefinedCExamples.examples.shift.generated_proof_times_two

/- Generated from [examples/shift.c]. -/
section proof_times_two
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [times_two]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_times_two  :
    ⊢ typed_function (GF := GF) impl_times_two (type_of_times_two ) := by
    start_function "times_two" (x) => arg_x
    prepare_parameters (x)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "times_two" ["#0"]
end proof_times_two
end RefinedCExamples.examples.shift.generated_proof_times_two
