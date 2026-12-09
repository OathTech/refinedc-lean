import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t11_tree_set.generated_code
import RefinedCExamples.tutorial.t11_tree_set.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t11_tree_set.generated_code RefinedCExamples.tutorial.t11_tree_set.generated_spec
namespace RefinedCExamples.tutorial.t11_tree_set.generated_proof_free_tree

/- Generated from [tutorial/t11_tree_set.c]. -/
section proof_free_tree
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [free_tree]. -/
  theorem type_free_tree (global_free_tree global_tfree : loc)  :
    ⊢ global_free_tree ◁ᵥ global_free_tree @@ function_ptr type_of_free_tree -∗
    global_tfree ◁ᵥ global_tfree @@ function_ptr type_of_tfree -∗
    typed_function (GF := GF) (impl_free_tree global_free_tree global_tfree) (type_of_free_tree ) := by
    start_function "free_tree" (p) => arg_t
    prepare_parameters (p)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "free_tree" ["#0"]
end proof_free_tree
end RefinedCExamples.tutorial.t11_tree_set.generated_proof_free_tree
