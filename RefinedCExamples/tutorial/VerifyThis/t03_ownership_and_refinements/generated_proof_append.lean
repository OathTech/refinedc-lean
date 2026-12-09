import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.VerifyThis.t03_ownership_and_refinements.generated_code
import RefinedCExamples.tutorial.VerifyThis.t03_ownership_and_refinements.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.VerifyThis.t03_ownership_and_refinements.generated_code RefinedCExamples.tutorial.VerifyThis.t03_ownership_and_refinements.generated_spec
namespace RefinedCExamples.tutorial.VerifyThis.t03_ownership_and_refinements.generated_proof_append

/- Generated from [tutorial/VerifyThis/t03_ownership_and_refinements.c]. -/
section proof_append
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [append]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_append (global_append : loc)  :
    ⊢ global_append ◁ᵥ global_append @@ function_ptr type_of_append -∗
    typed_function (GF := GF) (impl_append global_append) (type_of_append ) := by
    start_function "append" ([[p xs] ys]) => arg_l arg_k
    prepare_parameters (p xs ys)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "append" ["#0"]
end proof_append
end RefinedCExamples.tutorial.VerifyThis.t03_ownership_and_refinements.generated_proof_append
