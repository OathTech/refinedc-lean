import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.extra.t01_side.generated_code
import RefinedCExamples.extra.t01_side.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.extra.t01_side.t01_side_extra
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.extra.t01_side.generated_code RefinedCExamples.extra.t01_side.generated_spec
open RefinedCExamples.extra.t01_side.t01_side_extra
namespace RefinedCExamples.extra.t01_side.generated_proof_first_below

/- Generated from [extra/t01_side.c]. -/
section proof_first_below
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [first_below]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_first_below  :
    ⊢ typed_function (GF := GF) impl_first_below (type_of_first_below ) := by
    start_function "first_below" ([a b]) => arg_a arg_b
    prepare_parameters (a b)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "first_below" ["#0"]
end proof_first_below
end RefinedCExamples.extra.t01_side.generated_proof_first_below
