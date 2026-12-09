import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import ExampleProject.src.provider_code_import.generated_code
import ExampleProject.src.provider_code_import.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open ExampleProject.src.provider_code_import.generated_code ExampleProject.src.provider_code_import.generated_spec
namespace ExampleProject.src.provider_code_import.generated_proof_keep_buffer

/- Generated from [src/provider_code_import.c]. -/
section proof_keep_buffer
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [keep_buffer]. -/
  rc_omit_unused [GlobalG GF] [MallocG GF] in
  theorem type_keep_buffer  :
    ⊢ typed_function (GF := GF) impl_keep_buffer (type_of_keep_buffer ) := by
    start_function "keep_buffer" ([s p]) => arg_p
    prepare_parameters (s p)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "keep_buffer" ["#0"]
end proof_keep_buffer
end ExampleProject.src.provider_code_import.generated_proof_keep_buffer
