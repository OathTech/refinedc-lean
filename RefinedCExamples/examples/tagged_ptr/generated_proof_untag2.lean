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
namespace RefinedCExamples.examples.tagged_ptr.generated_proof_untag2

/- Generated from [examples/tagged_ptr.c]. -/
section proof_untag2
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [untag2]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_untag2 (global_copy_alloc_id : loc)  :
    ⊢ global_copy_alloc_id ◁ᵥ global_copy_alloc_id @@ inline_function_ptr impl_copy_alloc_id -∗
    typed_function (GF := GF) (impl_untag2 global_copy_alloc_id) (type_of_untag2 ) := by
    start_function "untag2" ([r ty]) => arg_p local_i
    prepare_parameters (r ty)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "untag2" ["#0"]
end proof_untag2
end RefinedCExamples.examples.tagged_ptr.generated_proof_untag2
