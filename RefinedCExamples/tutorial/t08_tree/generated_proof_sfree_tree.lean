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
namespace RefinedCExamples.tutorial.t08_tree.generated_proof_sfree_tree

/- Generated from [tutorial/t08_tree.c]. -/
section proof_sfree_tree
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [sfree_tree]. -/
  theorem type_sfree_tree (global_free_tree : loc)  :
    ⊢ global_free_tree ◁ᵥ global_free_tree @@ function_ptr type_of_free_tree -∗
    typed_function (GF := GF) (impl_sfree_tree global_free_tree) (type_of_sfree_tree ) := by
    start_function "sfree_tree" (p) => arg_t
    prepare_parameters (p)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "sfree_tree" ["#0"]
end proof_sfree_tree
end RefinedCExamples.tutorial.t08_tree.generated_proof_sfree_tree
