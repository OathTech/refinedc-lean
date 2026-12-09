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
namespace RefinedCExamples.examples.intptr.generated_proof_min_ptr_val2

/- Generated from [examples/intptr.c]. -/
section proof_min_ptr_val2
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [min_ptr_val2]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_min_ptr_val2  :
    ⊢ typed_function (GF := GF) impl_min_ptr_val2 (type_of_min_ptr_val2 ) := by
    start_function "min_ptr_val2" ([p1 p2]) => arg_p1 arg_p2 local_i2 local_i1
    prepare_parameters (p1 p2)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "min_ptr_val2" ["#0"]
end proof_min_ptr_val2
end RefinedCExamples.examples.intptr.generated_proof_min_ptr_val2
