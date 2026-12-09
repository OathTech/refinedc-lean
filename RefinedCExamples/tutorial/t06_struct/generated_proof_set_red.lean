import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t06_struct.generated_code
import RefinedCExamples.tutorial.t06_struct.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t06_struct.generated_code RefinedCExamples.tutorial.t06_struct.generated_spec
namespace RefinedCExamples.tutorial.t06_struct.generated_proof_set_red

/- Generated from [tutorial/t06_struct.c]. -/
section proof_set_red
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [set_red]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_set_red  :
    ⊢ typed_function (GF := GF) impl_set_red (type_of_set_red ) := by
    start_function "set_red" ([[p c] r]) => arg_c arg_r
    prepare_parameters (p c r)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "set_red" ["#0"]
end proof_set_red
end RefinedCExamples.tutorial.t06_struct.generated_proof_set_red
