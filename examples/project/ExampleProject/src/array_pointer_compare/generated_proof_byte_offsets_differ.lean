import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import ExampleProject.src.array_pointer_compare.generated_code
import ExampleProject.src.array_pointer_compare.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open ExampleProject.src.array_pointer_compare.generated_code ExampleProject.src.array_pointer_compare.generated_spec
namespace ExampleProject.src.array_pointer_compare.generated_proof_byte_offsets_differ

/- Generated from [src/array_pointer_compare.c]. -/
section proof_byte_offsets_differ
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [byte_offsets_differ]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_byte_offsets_differ  :
    ⊢ typed_function (GF := GF) impl_byte_offsets_differ (type_of_byte_offsets_differ ) := by
    start_function "byte_offsets_differ" ([[[base i] j] n]) => arg_p arg_q
    prepare_parameters (base i j n)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "byte_offsets_differ" ["#0"]
end proof_byte_offsets_differ
end ExampleProject.src.array_pointer_compare.generated_proof_byte_offsets_differ
