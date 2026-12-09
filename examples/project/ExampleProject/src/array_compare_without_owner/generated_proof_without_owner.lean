import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import ExampleProject.src.array_compare_without_owner.generated_code
import ExampleProject.src.array_compare_without_owner.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open ExampleProject.src.array_compare_without_owner.generated_code ExampleProject.src.array_compare_without_owner.generated_spec
namespace ExampleProject.src.array_compare_without_owner.generated_proof_without_owner

/- Generated from [src/array_compare_without_owner.c]. -/
section proof_without_owner
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [without_owner]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_without_owner  :
    ⊢ typed_function (GF := GF) impl_without_owner (type_of_without_owner ) := by
    start_function "without_owner" ([[[base i] j] n]) => arg_p arg_q
    prepare_parameters (base i j n)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "without_owner" ["#0"]
end proof_without_owner
end ExampleProject.src.array_compare_without_owner.generated_proof_without_owner
