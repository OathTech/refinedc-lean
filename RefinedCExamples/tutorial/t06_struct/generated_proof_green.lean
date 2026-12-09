import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t06_struct.generated_code
import RefinedCExamples.tutorial.t06_struct.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t06_struct.generated_code RefinedCExamples.tutorial.t06_struct.generated_spec
namespace RefinedCExamples.tutorial.t06_struct.generated_proof_green

/- Generated from [tutorial/t06_struct.c]. -/
section proof_green
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [green]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_green  :
    ⊢ typed_function (GF := GF) impl_green (type_of_green ) := by
    start_function "green" (g) => arg_g
    prepare_parameters (g)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "green" ["#0"]
end proof_green
end RefinedCExamples.tutorial.t06_struct.generated_proof_green
