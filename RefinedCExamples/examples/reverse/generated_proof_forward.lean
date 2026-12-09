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
namespace RefinedCExamples.examples.reverse.generated_proof_forward

/- Generated from [examples/reverse.c]. -/
section proof_forward
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [forward]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_forward  :
    ⊢ typed_function (GF := GF) impl_forward (type_of_forward ) := by
    start_function "forward" (l) => arg_p local_prev local_cur
    prepare_parameters (l)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ l1 : List (RefinedType GF),
        ∃ pc : loc,
        local_cur ◁ₗ uninit void* ∗
        local_prev ◁ₗ (pc @@ (&own (l1 @@ (list_t)))) ∗
        arg_p ◁ₗ (wand (pc ◁ₗ l1 @@ list_t) (l @@ (list_t)))
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "forward" ["#0", "#1"]
end proof_forward
end RefinedCExamples.examples.reverse.generated_proof_forward
