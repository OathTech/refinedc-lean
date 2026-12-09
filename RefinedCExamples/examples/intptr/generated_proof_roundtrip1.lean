import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.intptr.generated_code
import RefinedCExamples.examples.intptr.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.intptr.generated_code RefinedCExamples.examples.intptr.generated_spec
namespace RefinedCExamples.examples.intptr.generated_proof_roundtrip1

/- Generated from [examples/intptr.c]. -/
section proof_roundtrip1
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [roundtrip1]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_roundtrip1  :
    ⊢ typed_function (GF := GF) impl_roundtrip1 (type_of_roundtrip1 ) := by
    start_function "roundtrip1" (p) => arg_p local_i local_q
    prepare_parameters (p)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "roundtrip1" ["#0"]
end proof_roundtrip1
end RefinedCExamples.examples.intptr.generated_proof_roundtrip1
