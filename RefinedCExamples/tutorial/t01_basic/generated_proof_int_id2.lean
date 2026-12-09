import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t01_basic.generated_code
import RefinedCExamples.tutorial.t01_basic.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t01_basic.generated_code RefinedCExamples.tutorial.t01_basic.generated_spec
namespace RefinedCExamples.tutorial.t01_basic.generated_proof_int_id2

/- Generated from [tutorial/t01_basic.c]. -/
section proof_int_id2
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [int_id2]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_int_id2  :
    ⊢ typed_function (GF := GF) impl_int_id2 (type_of_int_id2 ) := by
    start_function "int_id2" (n) => arg_a
    prepare_parameters (n)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "int_id2" ["#0"]
end proof_int_id2
end RefinedCExamples.tutorial.t01_basic.generated_proof_int_id2
