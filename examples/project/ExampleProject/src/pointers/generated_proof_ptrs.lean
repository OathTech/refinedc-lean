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
namespace ExampleProject.src.pointers.generated_proof_ptrs

/- Generated from [src/pointers.c]. -/
section proof_ptrs
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [ptrs]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_ptrs  :
    ⊢ typed_function (GF := GF) impl_ptrs (type_of_ptrs ) := by
    start_function "ptrs" (p) => arg_b arg_p local_p1 local_p2
    prepare_parameters (p)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "ptrs" ["#0"]
end proof_ptrs
end ExampleProject.src.pointers.generated_proof_ptrs
