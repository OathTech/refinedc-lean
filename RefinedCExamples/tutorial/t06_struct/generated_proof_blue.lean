import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t06_struct.generated_code
import RefinedCExamples.tutorial.t06_struct.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t06_struct.generated_code RefinedCExamples.tutorial.t06_struct.generated_spec
namespace RefinedCExamples.tutorial.t06_struct.generated_proof_blue

/- Generated from [tutorial/t06_struct.c]. -/
section proof_blue
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [blue]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_blue  :
    ⊢ typed_function (GF := GF) impl_blue (type_of_blue ) := by
    start_function "blue" (b) => arg_b local_c
    prepare_parameters (b)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "blue" ["#0"]
end proof_blue
end RefinedCExamples.tutorial.t06_struct.generated_proof_blue
