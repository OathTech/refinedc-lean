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
namespace RefinedCExamples.tutorial.t11_tree_set.generated_proof_remove

/- Generated from [tutorial/t11_tree_set.c]. -/
section proof_remove
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [remove]. -/
  theorem type_remove (global_remove global_tfree global_tree_max : loc)  :
    ⊢ global_remove ◁ᵥ global_remove @@ function_ptr type_of_remove -∗
    global_tfree ◁ᵥ global_tfree @@ function_ptr type_of_tfree -∗
    global_tree_max ◁ᵥ global_tree_max @@ function_ptr type_of_tree_max -∗
    typed_function (GF := GF) (impl_remove global_remove global_tfree global_tree_max) (type_of_remove ) := by
    start_function "remove" ([[p s] k]) => arg_t arg_k local_m local_tmp
    prepare_parameters (p s k)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "remove" ["#0"] [
      (liAllGoals (liTry (liApply Int.lt_iff_le_and_ne))),
      (liAllGoals (liTry (liRw [difference_union_L, difference_union_distr_l_L, difference_diag_L, difference_disjoint_L]; move: (H0 x2) (H1 x2); clear -H9))),
      (liAllGoals (liTry (set_unfold_trigger; naive_solver (trigger_foralls; liLia); liAllGoals done))),
    ]
end proof_remove
end RefinedCExamples.tutorial.t11_tree_set.generated_proof_remove
