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
namespace RefinedCExamples.tutorial.t11_tree_set.generated_proof_insert

/- Generated from [tutorial/t11_tree_set.c]. -/
section proof_insert
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [insert]. -/
  theorem type_insert (global_node : loc)  :
    ⊢ global_node ◁ᵥ global_node @@ function_ptr type_of_node -∗
    typed_function (GF := GF) (impl_insert global_node) (type_of_insert ) := by
    start_function "insert" ([[p s] k]) => arg_t arg_k local_cur
    prepare_parameters (p s k)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ cur_p : loc,
        ∃ cur_s : gset Int,
        arg_k ◁ₗ (k @@ (int (size_t))) ∗
        local_cur ◁ₗ (cur_p @@ (&own (cur_s @@ (tree_t)))) ∗
        arg_t ◁ₗ (p @@ (&own (wand (cur_p ◁ₗ ({k} ∪ cur_s) @@ tree_t) (({k} ∪ s) @@ (tree_t)))))
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "insert" ["#0", "#1"] [
      (liAllGoals (liTry (set_unfold; (liFirst | solve_goal | naive_solver liLia); liAllGoals done))),
    ]
end proof_insert
end RefinedCExamples.tutorial.t11_tree_set.generated_proof_insert
