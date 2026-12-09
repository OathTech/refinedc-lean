import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t06_struct.generated_code
import RefinedCExamples.tutorial.t06_struct.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t06_struct.generated_code RefinedCExamples.tutorial.t06_struct.generated_spec
namespace RefinedCExamples.tutorial.t06_struct.generated_proof_getblue

/- Generated from [tutorial/t06_struct.c]. -/
section proof_getblue
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [getblue]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_getblue  :
    ⊢ typed_function (GF := GF) impl_getblue (type_of_getblue ) := by
    start_function "getblue" ([[r g] b]) => arg_b
    prepare_parameters (r g b)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "getblue" ["#0"]
end proof_getblue
end RefinedCExamples.tutorial.t06_struct.generated_proof_getblue
