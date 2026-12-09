import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.VerifyThis.t02_ownership.generated_code
import RefinedCExamples.tutorial.VerifyThis.t02_ownership.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.VerifyThis.t02_ownership.generated_code RefinedCExamples.tutorial.VerifyThis.t02_ownership.generated_spec
namespace RefinedCExamples.tutorial.VerifyThis.t02_ownership.generated_proof_append_2

/- Generated from [tutorial/VerifyThis/t02_ownership.c]. -/
section proof_append_2
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [append_2]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_append_2 (global_append_2 : loc)  :
    ⊢ global_append_2 ◁ᵥ global_append_2 @@ function_ptr type_of_append_2 -∗
    typed_function (GF := GF) (impl_append_2 global_append_2) (type_of_append_2 ) := by
    start_function "append_2" (p) => arg_l arg_k
    prepare_parameters (p)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "append_2" ["#0"]
end proof_append_2
end RefinedCExamples.tutorial.VerifyThis.t02_ownership.generated_proof_append_2
