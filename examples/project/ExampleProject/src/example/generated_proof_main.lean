import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import ExampleProject.src.example.generated_code
import ExampleProject.src.example.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open ExampleProject.src.example.generated_code ExampleProject.src.example.generated_spec
namespace ExampleProject.src.example.generated_proof_main

/- Generated from [src/example.c]. -/
section proof_main
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [main]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_main (global_add3 : loc)  :
    ⊢ global_add3 ◁ᵥ global_add3 @@ function_ptr type_of_add3 -∗
    typed_function (GF := GF) (impl_main global_add3) (type_of_main ) := by
    start_function "main" ([]) => local_a
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "main" ["#0"]
end proof_main
end ExampleProject.src.example.generated_proof_main
