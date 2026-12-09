import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import ExampleProject.src.t03_list.generated_code
import ExampleProject.src.t03_list.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open ExampleProject.src.t03_list.generated_code ExampleProject.src.t03_list.generated_spec
namespace ExampleProject.src.t03_list.generated_proof_init

/- Generated from [src/t03_list.c]. -/
section proof_init
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [init]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_init  :
    ⊢ typed_function (GF := GF) impl_init (type_of_init ) := by
    start_function "init" ([])
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "init" ["#0"]
end proof_init
end ExampleProject.src.t03_list.generated_proof_init
