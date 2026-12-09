import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.extra.t01_stop.generated_code
import RefinedCExamples.extra.t01_stop.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.extra.t01_stop.generated_code RefinedCExamples.extra.t01_stop.generated_spec
namespace RefinedCExamples.extra.t01_stop.generated_proof_int_id_stop

/- Generated from [extra/t01_stop.c]. -/
section proof_int_id_stop
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [int_id_stop]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_int_id_stop  :
    ⊢ typed_function (GF := GF) impl_int_id_stop (type_of_int_id_stop ) := by
    start_function "int_id_stop" ([]) => arg_a
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "int_id_stop" ["#0"]
end proof_int_id_stop
end RefinedCExamples.extra.t01_stop.generated_proof_int_id_stop
