import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t09_switch.generated_code
import RefinedCExamples.tutorial.t09_switch.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t09_switch.generated_code RefinedCExamples.tutorial.t09_switch.generated_spec
namespace RefinedCExamples.tutorial.t09_switch.generated_proof_incr_less_than_5

/- Generated from [tutorial/t09_switch.c]. -/
section proof_incr_less_than_5
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [incr_less_than_5]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_incr_less_than_5  :
    ⊢ typed_function (GF := GF) impl_incr_less_than_5 (type_of_incr_less_than_5 ) := by
    start_function "incr_less_than_5" (i) => arg_i local_o
    prepare_parameters (i)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "incr_less_than_5" ["#0"]
end proof_incr_less_than_5
end RefinedCExamples.tutorial.t09_switch.generated_proof_incr_less_than_5
