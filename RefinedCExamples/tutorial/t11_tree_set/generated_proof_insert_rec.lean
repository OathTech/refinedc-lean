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
namespace RefinedCExamples.tutorial.t11_tree_set.generated_proof_insert_rec

/- Generated from [tutorial/t11_tree_set.c]. -/
section proof_insert_rec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [insert_rec]. -/
  theorem type_insert_rec (global_insert_rec global_node : loc)  :
    ⊢ global_insert_rec ◁ᵥ global_insert_rec @@ function_ptr type_of_insert_rec -∗
    global_node ◁ᵥ global_node @@ function_ptr type_of_node -∗
    typed_function (GF := GF) (impl_insert_rec global_insert_rec global_node) (type_of_insert_rec ) := by
    start_function "insert_rec" ([[p s] k]) => arg_t arg_k
    prepare_parameters (p s k)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "insert_rec" ["#0"] [
      (liAllGoals (liTry (set_unfold; (liFirst | solve_goal | naive_solver liLia); liAllGoals done))),
    ]
end proof_insert_rec
end RefinedCExamples.tutorial.t11_tree_set.generated_proof_insert_rec
