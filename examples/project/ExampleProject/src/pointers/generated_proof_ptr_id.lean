import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import ExampleProject.src.pointers.generated_code
import ExampleProject.src.pointers.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open ExampleProject.src.pointers.generated_code ExampleProject.src.pointers.generated_spec
namespace ExampleProject.src.pointers.generated_proof_ptr_id

/- Generated from [src/pointers.c]. -/
section proof_ptr_id
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [ptr_id]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_ptr_id  :
    ⊢ typed_function (GF := GF) impl_ptr_id (type_of_ptr_id ) := by
    start_function "ptr_id" ([p ty]) => arg_p arg_x
    prepare_parameters (p ty)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "ptr_id" ["#0"]
end proof_ptr_id
end ExampleProject.src.pointers.generated_proof_ptr_id
