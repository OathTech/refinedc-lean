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
namespace RefinedCExamples.tutorial.t08_tree.generated_proof_remove

/- Generated from [tutorial/t08_tree.c]. -/
section proof_remove
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [remove]. -/
  -- maxHeartbeats 270000 for this theorem (the source's recipe.env): the removal with tree_remove unfolded at each node closes at about 210000 heartbeats (that rung closed three times) and stops at 208000 (bisection to about 5%, 2026-12-01); 270000 is 30% above the highest stop seen
  set_option maxHeartbeats 270000 in
  theorem type_remove (global_remove global_tfree global_tree_max : loc)  :
    ⊢ global_remove ◁ᵥ global_remove @@ function_ptr type_of_remove -∗
    global_tfree ◁ᵥ global_tfree @@ function_ptr type_of_tfree -∗
    global_tree_max ◁ᵥ global_tree_max @@ function_ptr type_of_tree_max -∗
    typed_function (GF := GF) (impl_remove global_remove global_tfree global_tree_max) (type_of_remove ) := by
    start_function "remove" ([[p t] k]) => arg_t arg_k local_m local_tmp
    prepare_parameters (p t k)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "remove" ["#0"]
end proof_remove
end RefinedCExamples.tutorial.t08_tree.generated_proof_remove
