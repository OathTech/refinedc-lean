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
namespace RefinedCExamples.tutorial.t08_tree.generated_proof_sremove

/- Generated from [tutorial/t08_tree.c]. -/
section proof_sremove
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [sremove]. -/
  theorem type_sremove (global_remove : loc)  :
    ⊢ global_remove ◁ᵥ global_remove @@ function_ptr type_of_remove -∗
    typed_function (GF := GF) (impl_sremove global_remove) (type_of_sremove ) := by
    start_function "sremove" ([[p s] k]) => arg_t arg_k
    prepare_parameters (p s k)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "sremove" ["#0"] [
      tree_rel_remove,
    ]
end proof_sremove
end RefinedCExamples.tutorial.t08_tree.generated_proof_sremove
