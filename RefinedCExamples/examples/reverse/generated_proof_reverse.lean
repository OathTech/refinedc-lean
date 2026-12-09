import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.reverse.generated_code
import RefinedCExamples.examples.reverse.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.LeanSupport.List
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.reverse.generated_code RefinedCExamples.examples.reverse.generated_spec
open RefinedC.LeanSupport.List
namespace RefinedCExamples.examples.reverse.generated_proof_reverse

/- Generated from [examples/reverse.c]. -/
section proof_reverse
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [reverse]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_reverse  :
    ⊢ typed_function (GF := GF) impl_reverse (type_of_reverse ) := by
    start_function "reverse" (l) => arg_p local_v local_w local_t
    prepare_parameters (l)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ l1 : List (RefinedType GF),
        ∃ l2 : List (RefinedType GF),
        local_t ◁ₗ uninit void* ∗
        local_w ◁ₗ (l1 @@ (list_t)) ∗
        local_v ◁ₗ (l2 @@ (list_t)) ∗
        arg_p ◁ₗ (uninit (void*)) ∗
        ⌜l = l1.reverse ++ l2⌝
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "reverse" ["#0", "#1"]
end proof_reverse
end RefinedCExamples.examples.reverse.generated_proof_reverse
