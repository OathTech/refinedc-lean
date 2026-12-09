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
namespace RefinedCExamples.examples.tagged_ptr.generated_proof_test

/- Generated from [examples/tagged_ptr.c]. -/
section proof_test
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [test]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_test (global_tag global_tag_of global_untag : loc)  :
    ⊢ global_tag ◁ᵥ global_tag @@ function_ptr type_of_tag -∗
    global_tag_of ◁ᵥ global_tag_of @@ function_ptr type_of_tag_of -∗
    global_untag ◁ᵥ global_untag @@ function_ptr type_of_untag -∗
    typed_function (GF := GF) (impl_test global_tag global_tag_of global_untag) (type_of_test ) := by
    start_function "test" ([]) => local_tp local_x local_px
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "test" ["#0"]
end proof_test
end RefinedCExamples.examples.tagged_ptr.generated_proof_test
