import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t08_tree.generated_code
import RefinedCExamples.tutorial.t08_tree.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.tutorial.t08_tree.t08_tree_extra
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t08_tree.generated_code RefinedCExamples.tutorial.t08_tree.generated_spec
open RefinedCExamples.tutorial.t08_tree.t08_tree_extra
namespace RefinedCExamples.tutorial.t08_tree.generated_proof_sinit

/- Generated from [tutorial/t08_tree.c]. -/
section proof_sinit
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [sinit]. -/
  theorem type_sinit (global_init : loc)  :
    ⊢ global_init ◁ᵥ global_init @@ function_ptr type_of_init -∗
    typed_function (GF := GF) (impl_sinit global_init) (type_of_sinit ) := by
    start_function "sinit" (k) => arg_key
    prepare_parameters (k)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "sinit" ["#0"] [
      (liAllGoals (liTry (liApply NodeRel <;> (liTry (liApply LeafRel)) <;> set_solver))),
    ]
end proof_sinit
end RefinedCExamples.tutorial.t08_tree.generated_proof_sinit
