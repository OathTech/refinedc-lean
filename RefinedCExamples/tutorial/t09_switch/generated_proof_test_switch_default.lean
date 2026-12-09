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
namespace RefinedCExamples.tutorial.t09_switch.generated_proof_test_switch_default

/- Generated from [tutorial/t09_switch.c]. -/
section proof_test_switch_default
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [test_switch_default]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_test_switch_default  :
    ⊢ typed_function (GF := GF) impl_test_switch_default (type_of_test_switch_default ) := by
    start_function "test_switch_default" (i) => arg_i local_o
    prepare_parameters (i)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "test_switch_default" ["#0"]
end proof_test_switch_default
end RefinedCExamples.tutorial.t09_switch.generated_proof_test_switch_default
