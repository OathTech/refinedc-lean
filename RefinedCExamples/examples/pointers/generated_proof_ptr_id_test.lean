import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.pointers.generated_code
import RefinedCExamples.examples.pointers.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.pointers.generated_code RefinedCExamples.examples.pointers.generated_spec
namespace RefinedCExamples.examples.pointers.generated_proof_ptr_id_test

/- Generated from [examples/pointers.c]. -/
section proof_ptr_id_test
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [ptr_id_test]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_ptr_id_test (global_ptr_id : loc)  :
    ⊢ global_ptr_id ◁ᵥ global_ptr_id @@ function_ptr type_of_ptr_id -∗
    typed_function (GF := GF) (impl_ptr_id_test global_ptr_id) (type_of_ptr_id_test ) := by
    start_function "ptr_id_test" ([]) => local_x
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "ptr_id_test" ["#0"]
end proof_ptr_id_test
end RefinedCExamples.examples.pointers.generated_proof_ptr_id_test
