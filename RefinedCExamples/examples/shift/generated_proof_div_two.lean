import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.shift.generated_code
import RefinedCExamples.examples.shift.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.shift.generated_code RefinedCExamples.examples.shift.generated_spec
namespace RefinedCExamples.examples.shift.generated_proof_div_two

/- Generated from [examples/shift.c]. -/
section proof_div_two
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [div_two]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_div_two  :
    ⊢ typed_function (GF := GF) impl_div_two (type_of_div_two ) := by
    start_function "div_two" (x) => arg_x
    prepare_parameters (x)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "div_two" ["#0"] [
      · (liRw [Z.shiftr_eq_div_pow _ _ (by liOmega)]; done),
    ]
end proof_div_two
end RefinedCExamples.examples.shift.generated_proof_div_two
