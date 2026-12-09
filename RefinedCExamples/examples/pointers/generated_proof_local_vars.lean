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
namespace RefinedCExamples.examples.pointers.generated_proof_local_vars

/- Generated from [examples/pointers.c]. -/
section proof_local_vars
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [local_vars]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_local_vars  :
    ⊢ typed_function (GF := GF) impl_local_vars (type_of_local_vars ) := by
    start_function "local_vars" ([]) => arg_b local_var local_dummy local_p
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "local_vars" ["#0"]
end proof_local_vars
end RefinedCExamples.examples.pointers.generated_proof_local_vars
