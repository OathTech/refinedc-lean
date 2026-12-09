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
namespace RefinedCExamples.tutorial.t08_tree.generated_proof_member

/- Generated from [tutorial/t08_tree.c]. -/
section proof_member
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [member]. -/
  -- maxHeartbeats 460000 for this theorem (the source's recipe.env): the loop over the tree with tree_member unfolded at each node closes at about 370000 heartbeats (that rung closed three times) and stops at 360000 (bisection to about 5%, 2026-12-01); 460000 is 28% above the highest stop seen
  set_option maxHeartbeats 460000 in
  rc_omit_unused [GlobalG GF] in
  theorem type_member  :
    ⊢ typed_function (GF := GF) impl_member (type_of_member ) := by
    start_function "member" ([[p t] k]) => arg_t arg_k local_cur
    prepare_parameters (p t k)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ p_cur : loc,
        ∃ branch : tree Int,
        arg_k ◁ₗ (k @@ (int (i32))) ∗
        local_cur ◁ₗ (p_cur @@ (&own (branch @@ (tree_t)))) ∗
        arg_t ◁ₗ (p @@ (&own (wand (p_cur ◁ₗ branch @@ tree_t) (t @@ (tree_t))))) ∗
        ⌜tree_member k t = true ↔ tree_member k branch = true⌝
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "member" ["#0", "#1"]
end proof_member
end RefinedCExamples.tutorial.t08_tree.generated_proof_member
