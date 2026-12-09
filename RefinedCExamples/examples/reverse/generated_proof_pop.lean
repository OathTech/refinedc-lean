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
namespace RefinedCExamples.examples.reverse.generated_proof_pop

/- Generated from [examples/reverse.c]. -/
section proof_pop
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [pop]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_pop  :
    ⊢ typed_function (GF := GF) impl_pop (type_of_pop ) := by
    start_function "pop" ([l p]) => arg_p local_ret
    prepare_parameters (l p)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "pop" ["#0"]
end proof_pop
end RefinedCExamples.examples.reverse.generated_proof_pop
