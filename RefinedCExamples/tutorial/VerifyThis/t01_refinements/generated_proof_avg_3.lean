import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.VerifyThis.t01_refinements.generated_code
import RefinedCExamples.tutorial.VerifyThis.t01_refinements.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.VerifyThis.t01_refinements.generated_code RefinedCExamples.tutorial.VerifyThis.t01_refinements.generated_spec
namespace RefinedCExamples.tutorial.VerifyThis.t01_refinements.generated_proof_avg_3

/- Generated from [tutorial/VerifyThis/t01_refinements.c]. -/
section proof_avg_3
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [avg_3]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_avg_3  :
    ⊢ typed_function (GF := GF) impl_avg_3 (type_of_avg_3 ) := by
    start_function "avg_3" ([]) => arg_a arg_b local_low local_high
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "avg_3" ["#0"]
end proof_avg_3
end RefinedCExamples.tutorial.VerifyThis.t01_refinements.generated_proof_avg_3
