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
namespace RefinedCExamples.extra.t01_side.generated_proof_pick_smaller

/- Generated from [extra/t01_side.c]. -/
section proof_pick_smaller
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [pick_smaller]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_pick_smaller  :
    ⊢ typed_function (GF := GF) impl_pick_smaller (type_of_pick_smaller ) := by
    start_function "pick_smaller" ([a b]) => arg_a arg_b
    prepare_parameters (a b)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "pick_smaller" ["#0"] [
      smaller_of_lt,
      smaller_of_not_lt,
    ]
end proof_pick_smaller
end RefinedCExamples.extra.t01_side.generated_proof_pick_smaller
