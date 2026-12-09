import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import ExampleProject.src.example.generated_code
import ExampleProject.src.example.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open ExampleProject.src.example.generated_code ExampleProject.src.example.generated_spec
namespace ExampleProject.src.example.generated_proof_add3

/- Generated from [src/example.c]. -/
section proof_add3
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [add3]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_add3  :
    ⊢ typed_function (GF := GF) impl_add3 (type_of_add3 ) := by
    start_function "add3" ([[nx ny] nz]) => arg_x arg_y arg_z local_r
    prepare_parameters (nx ny nz)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "add3" ["#0"]
end proof_add3
end ExampleProject.src.example.generated_proof_add3
