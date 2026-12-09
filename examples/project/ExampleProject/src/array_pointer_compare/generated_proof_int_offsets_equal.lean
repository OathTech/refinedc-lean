import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import ExampleProject.src.array_pointer_compare.generated_code
import ExampleProject.src.array_pointer_compare.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open ExampleProject.src.array_pointer_compare.generated_code ExampleProject.src.array_pointer_compare.generated_spec
namespace ExampleProject.src.array_pointer_compare.generated_proof_int_offsets_equal

/- Generated from [src/array_pointer_compare.c]. -/
section proof_int_offsets_equal
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [int_offsets_equal]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_int_offsets_equal  :
    ⊢ typed_function (GF := GF) impl_int_offsets_equal (type_of_int_offsets_equal ) := by
    start_function "int_offsets_equal" ([[[base i] j] xs]) => arg_p arg_q
    prepare_parameters (base i j xs)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "int_offsets_equal" ["#0"]
end proof_int_offsets_equal
end ExampleProject.src.array_pointer_compare.generated_proof_int_offsets_equal
