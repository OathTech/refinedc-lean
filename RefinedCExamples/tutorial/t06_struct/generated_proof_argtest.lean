import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t06_struct.generated_code
import RefinedCExamples.tutorial.t06_struct.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t06_struct.generated_code RefinedCExamples.tutorial.t06_struct.generated_spec
namespace RefinedCExamples.tutorial.t06_struct.generated_proof_argtest

/- Generated from [tutorial/t06_struct.c]. -/
section proof_argtest
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [argtest]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_argtest (global_blue global_getblue : loc)  :
    ⊢ global_blue ◁ᵥ global_blue @@ function_ptr type_of_blue -∗
    global_getblue ◁ᵥ global_getblue @@ function_ptr type_of_getblue -∗
    typed_function (GF := GF) (impl_argtest global_blue global_getblue) (type_of_argtest ) := by
    start_function "argtest" ([])
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "argtest" ["#0"]
end proof_argtest
end RefinedCExamples.tutorial.t06_struct.generated_proof_argtest
