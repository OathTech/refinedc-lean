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
namespace RefinedCExamples.examples.tagged_ptr.generated_proof_tag

/- Generated from [examples/tagged_ptr.c]. -/
section proof_tag
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [tag]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_tag (global_copy_alloc_id : loc)  :
    ⊢ global_copy_alloc_id ◁ᵥ global_copy_alloc_id @@ inline_function_ptr impl_copy_alloc_id -∗
    typed_function (GF := GF) (impl_tag global_copy_alloc_id) (type_of_tag ) := by
    start_function "tag" ([[r t] ty]) => arg_p arg_t local_i local_new_i local_q
    prepare_parameters (r t ty)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "tag" ["#0"] [
      (liAllGoals (liRw [Z_lor_land_not]; solve_goal)),
    ]
end proof_tag
end RefinedCExamples.examples.tagged_ptr.generated_proof_tag
