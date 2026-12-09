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
namespace RefinedCExamples.examples.intptr.generated_proof_int_ptr1

/- Generated from [examples/intptr.c]. -/
section proof_int_ptr1
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [int_ptr1]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_int_ptr1  :
    ⊢ typed_function (GF := GF) impl_int_ptr1 (type_of_int_ptr1 ) := by
    start_function "int_ptr1" (l) => arg_p local_i
    prepare_parameters (l)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "int_ptr1" ["#0"]
end proof_int_ptr1
end RefinedCExamples.examples.intptr.generated_proof_int_ptr1
