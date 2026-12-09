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
namespace RefinedCExamples.tutorial.t08_tree.generated_proof_insert

/- Generated from [tutorial/t08_tree.c]. -/
section proof_insert
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [insert]. -/
  theorem type_insert (global_node : loc)  :
    ⊢ global_node ◁ᵥ global_node @@ function_ptr type_of_node -∗
    typed_function (GF := GF) (impl_insert global_node) (type_of_insert ) := by
    start_function "insert" ([[p t] k]) => arg_t arg_k local_cur
    prepare_parameters (p t k)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ p_cur : loc,
        ∃ branch : tree Int,
        arg_k ◁ₗ (k @@ (int (i32))) ∗
        local_cur ◁ₗ (p_cur @@ (&own (branch @@ (tree_t)))) ∗
        arg_t ◁ₗ (p @@ (&own (wand (p_cur ◁ₗ (tree_insert k branch) @@ tree_t) ((tree_insert k t) @@ (tree_t)))))
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "insert" ["#0", "#1"]
end proof_insert
end RefinedCExamples.tutorial.t08_tree.generated_proof_insert
