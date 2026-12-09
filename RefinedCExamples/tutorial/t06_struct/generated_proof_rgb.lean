import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t06_struct.generated_code
import RefinedCExamples.tutorial.t06_struct.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t06_struct.generated_code RefinedCExamples.tutorial.t06_struct.generated_spec
namespace RefinedCExamples.tutorial.t06_struct.generated_proof_rgb

/- Generated from [tutorial/t06_struct.c]. -/
section proof_rgb
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [rgb]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_rgb  :
    ⊢ typed_function (GF := GF) impl_rgb (type_of_rgb ) := by
    start_function "rgb" ([[r g] b]) => arg_r arg_g arg_b
    prepare_parameters (r g b)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "rgb" ["#0"]
end proof_rgb
end RefinedCExamples.tutorial.t06_struct.generated_proof_rgb
