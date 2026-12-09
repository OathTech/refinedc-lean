import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.pointers.generated_code
import RefinedCExamples.examples.pointers.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.pointers.generated_code RefinedCExamples.examples.pointers.generated_spec
namespace RefinedCExamples.examples.pointers.generated_proof_ptrs2

/- Generated from [examples/pointers.c]. -/
section proof_ptrs2
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [ptrs2]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_ptrs2  :
    ⊢ typed_function (GF := GF) impl_ptrs2 (type_of_ptrs2 ) := by
    start_function "ptrs2" (p) => arg_b arg_p local_p1
    prepare_parameters (p)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "ptrs2" ["#0"]
end proof_ptrs2
end RefinedCExamples.examples.pointers.generated_proof_ptrs2
