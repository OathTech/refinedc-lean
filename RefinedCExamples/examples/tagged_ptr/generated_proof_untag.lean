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
namespace RefinedCExamples.examples.tagged_ptr.generated_proof_untag

/- Generated from [examples/tagged_ptr.c]. -/
section proof_untag
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [untag]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_untag (global_tag : loc)  :
    ⊢ global_tag ◁ᵥ global_tag @@ function_ptr type_of_tag -∗
    typed_function (GF := GF) (impl_untag global_tag) (type_of_untag ) := by
    start_function "untag" ([r ty]) => arg_p
    prepare_parameters (r ty)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "untag" ["#0"]
end proof_untag
end RefinedCExamples.examples.tagged_ptr.generated_proof_untag
