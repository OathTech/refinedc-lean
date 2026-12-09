import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import ExampleProject.src.alignment_sar.generated_code
import ExampleProject.src.alignment_sar.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open ExampleProject.src.alignment_sar.generated_code ExampleProject.src.alignment_sar.generated_spec
namespace ExampleProject.src.alignment_sar.generated_proof_sar

/- Generated from [src/alignment_sar.c]. -/
section proof_sar
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [sar]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_sar  :
    ⊢ typed_function (GF := GF) impl_sar (type_of_sar ) := by
    start_function "sar" ([x k]) => arg_x arg_k
    prepare_parameters (x k)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "sar" ["#0"]
end proof_sar
end ExampleProject.src.alignment_sar.generated_proof_sar
