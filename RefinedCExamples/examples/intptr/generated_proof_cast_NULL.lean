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
namespace RefinedCExamples.examples.intptr.generated_proof_cast_NULL

/- Generated from [examples/intptr.c]. -/
section proof_cast_NULL
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [cast_NULL]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_cast_NULL  :
    ⊢ typed_function (GF := GF) impl_cast_NULL (type_of_cast_NULL ) := by
    start_function "cast_NULL" ([])
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "cast_NULL" ["#0"]
end proof_cast_NULL
end RefinedCExamples.examples.intptr.generated_proof_cast_NULL
