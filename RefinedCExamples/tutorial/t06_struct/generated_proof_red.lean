import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t06_struct.generated_code
import RefinedCExamples.tutorial.t06_struct.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t06_struct.generated_code RefinedCExamples.tutorial.t06_struct.generated_spec
namespace RefinedCExamples.tutorial.t06_struct.generated_proof_red

/- Generated from [tutorial/t06_struct.c]. -/
section proof_red
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [red]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_red  :
    ⊢ typed_function (GF := GF) impl_red (type_of_red ) := by
    start_function "red" (r) => arg_r local_c
    prepare_parameters (r)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "red" ["#0"]
end proof_red
end RefinedCExamples.tutorial.t06_struct.generated_proof_red
