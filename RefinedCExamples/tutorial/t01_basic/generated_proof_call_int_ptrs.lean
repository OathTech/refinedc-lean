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
namespace RefinedCExamples.tutorial.t01_basic.generated_proof_call_int_ptrs

/- Generated from [tutorial/t01_basic.c]. -/
section proof_call_int_ptrs
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [call_int_ptrs]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_call_int_ptrs (global_int_ptrs : loc)  :
    ⊢ global_int_ptrs ◁ᵥ global_int_ptrs @@ function_ptr type_of_int_ptrs -∗
    typed_function (GF := GF) (impl_call_int_ptrs global_int_ptrs) (type_of_call_int_ptrs ) := by
    start_function "call_int_ptrs" ([]) => local_p1 local_p2
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "call_int_ptrs" ["#0"]
end proof_call_int_ptrs
end RefinedCExamples.tutorial.t01_basic.generated_proof_call_int_ptrs
