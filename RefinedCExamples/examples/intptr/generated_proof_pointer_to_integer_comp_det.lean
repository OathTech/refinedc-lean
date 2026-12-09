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
namespace RefinedCExamples.examples.intptr.generated_proof_pointer_to_integer_comp_det

/- Generated from [examples/intptr.c]. -/
section proof_pointer_to_integer_comp_det
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [pointer_to_integer_comp_det]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_pointer_to_integer_comp_det  :
    ⊢ typed_function (GF := GF) impl_pointer_to_integer_comp_det (type_of_pointer_to_integer_comp_det ) := by
    start_function "pointer_to_integer_comp_det" ([]) => local_i local_x local_y local_j
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "pointer_to_integer_comp_det" ["#0"]
end proof_pointer_to_integer_comp_det
end RefinedCExamples.examples.intptr.generated_proof_pointer_to_integer_comp_det
