import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t02_evars.generated_code
import RefinedCExamples.tutorial.t02_evars.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t02_evars.generated_code RefinedCExamples.tutorial.t02_evars.generated_spec
namespace RefinedCExamples.tutorial.t02_evars.generated_proof_return_multiple_of_5

/- Generated from [tutorial/t02_evars.c]. -/
section proof_return_multiple_of_5
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [return_multiple_of_5]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_return_multiple_of_5  :
    ⊢ typed_function (GF := GF) impl_return_multiple_of_5 (type_of_return_multiple_of_5 ) := by
    start_function "return_multiple_of_5" ([])
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "return_multiple_of_5" ["#0"]
end proof_return_multiple_of_5
end RefinedCExamples.tutorial.t02_evars.generated_proof_return_multiple_of_5
