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
namespace RefinedCExamples.examples.intptr.generated_proof_roundtrip_and_read_past_the_end

/- Generated from [examples/intptr.c]. -/
section proof_roundtrip_and_read_past_the_end
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [roundtrip_and_read_past_the_end]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_roundtrip_and_read_past_the_end  :
    ⊢ typed_function (GF := GF) impl_roundtrip_and_read_past_the_end (type_of_roundtrip_and_read_past_the_end ) := by
    start_function "roundtrip_and_read_past_the_end" ([]) => local_x local_q local_p
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "roundtrip_and_read_past_the_end" ["#0"]
end proof_roundtrip_and_read_past_the_end
end RefinedCExamples.examples.intptr.generated_proof_roundtrip_and_read_past_the_end
