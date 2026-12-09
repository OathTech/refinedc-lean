import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import ExampleProject.src.provider_context.generated_code
import ExampleProject.src.provider_context.generated_spec
import ExampleProject.src.provider_context.provider_api
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open ExampleProject.src.provider_context.generated_code ExampleProject.src.provider_context.generated_spec
open ExampleProject.src.provider_context.provider_api
namespace ExampleProject.src.provider_context.generated_proof_visit

/- Generated from [src/provider_context.c]. -/
section proof_visit
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [visit]. -/
  rc_omit_unused [GlobalG GF] [MallocG GF] in
  theorem type_visit (global_inspect : loc)  :
    ⊢ global_inspect ◁ᵥ global_inspect @@ function_ptr type_of_inspect -∗
    typed_function (GF := GF) (impl_visit global_inspect) (type_of_visit ) := by
    start_function "visit" ([s p]) => arg_p
    prepare_parameters (s p)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "visit" ["#0"]
end proof_visit
end ExampleProject.src.provider_context.generated_proof_visit
