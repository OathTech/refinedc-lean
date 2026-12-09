import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.tagged_ptr.generated_code
import RefinedCExamples.examples.tagged_ptr.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.tagged_ptr.tagged_ptr_extra
import RefinedC.LeanSupport.GroundBounds
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.tagged_ptr.generated_code RefinedCExamples.examples.tagged_ptr.generated_spec
open RefinedCExamples.examples.tagged_ptr.tagged_ptr_extra RefinedC.LeanSupport.GroundBounds
namespace RefinedCExamples.examples.tagged_ptr.generated_proof_tag_of

/- Generated from [examples/tagged_ptr.c]. -/
section proof_tag_of
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [tag_of]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_tag_of  :
    ⊢ typed_function (GF := GF) impl_tag_of (type_of_tag_of ) := by
    start_function "tag_of" ([[r ty] v]) => arg_p local_i local_t
    prepare_parameters (r ty v)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "tag_of" ["#0"] [
      (liAllGoals (liRw [Z_land_add_l]; solve_goal)),
    ]
end proof_tag_of
end RefinedCExamples.examples.tagged_ptr.generated_proof_tag_of
