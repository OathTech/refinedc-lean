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
namespace RefinedCExamples.examples.tagged_ptr.generated_proof_is_aligned

/- Generated from [examples/tagged_ptr.c]. -/
section proof_is_aligned
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [is_aligned]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_is_aligned  :
    ⊢ typed_function (GF := GF) impl_is_aligned (type_of_is_aligned ) := by
    start_function "is_aligned" ([l n]) => arg_p local_i
    prepare_parameters (l n)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "is_aligned" ["#0"] [
      (liAllGoals (unfold_aligned_to; liSplit; solve_goal)),
    ]
end proof_is_aligned
end RefinedCExamples.examples.tagged_ptr.generated_proof_is_aligned
