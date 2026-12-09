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
namespace RefinedCExamples.examples.reverse.generated_proof_push

/- Generated from [examples/reverse.c]. -/
section proof_push
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [push]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_push  :
    ⊢ typed_function (GF := GF) impl_push (type_of_push ) := by
    start_function "push" ([l ty]) => arg_p arg_e arg_node
    prepare_parameters (l ty)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "push" ["#0"]
end proof_push
end RefinedCExamples.examples.reverse.generated_proof_push
