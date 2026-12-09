import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import ExampleProject.src.buffer_pointer_compare.generated_code
import ExampleProject.src.buffer_pointer_compare.generated_spec
import RefinedCExamples.libxml2.surface.buffer_core.buffer_storage
import RefinedCExamples.libxml2.surface.buffer_core.buffer_ops_rules
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open ExampleProject.src.buffer_pointer_compare.generated_code ExampleProject.src.buffer_pointer_compare.generated_spec
open RefinedCExamples.libxml2.surface.buffer_core.buffer_storage RefinedCExamples.libxml2.surface.buffer_core.buffer_ops_rules
namespace ExampleProject.src.buffer_pointer_compare.generated_proof_buffer_offsets_differ

/- Generated from [src/buffer_pointer_compare.c]. -/
section proof_buffer_offsets_differ
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [buffer_offsets_differ]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_buffer_offsets_differ  :
    ⊢ typed_function (GF := GF) impl_buffer_offsets_differ (type_of_buffer_offsets_differ ) := by
    start_function "buffer_offsets_differ" ([[[[base i] j] raw] mode]) => arg_p arg_q
    prepare_parameters (base i j raw mode)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "buffer_offsets_differ" ["#0"] [
      (all_goals (simp only [byteCells, List.length_map]; omega)),
    ]
end proof_buffer_offsets_differ
end ExampleProject.src.buffer_pointer_compare.generated_proof_buffer_offsets_differ
