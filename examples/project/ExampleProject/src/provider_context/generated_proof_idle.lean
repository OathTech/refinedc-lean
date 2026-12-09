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
namespace ExampleProject.src.provider_context.generated_proof_idle

/- Generated from [src/provider_context.c]. -/
section proof_idle
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [idle]. -/
  rc_omit_unused [GlobalG GF] [MallocG GF] in
  theorem type_idle  :
    ⊢ typed_function (GF := GF) impl_idle (type_of_idle ) := by
    start_function "idle" ([])
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "idle" ["#0"]
end proof_idle
end ExampleProject.src.provider_context.generated_proof_idle
