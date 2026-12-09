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
namespace RefinedCExamples.tutorial.t11_tree_set.generated_proof_member

/- Generated from [tutorial/t11_tree_set.c]. -/
section proof_member
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [member]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_member  :
    ⊢ typed_function (GF := GF) impl_member (type_of_member ) := by
    start_function "member" ([[p s] k]) => arg_t arg_k local_cur
    prepare_parameters (p s k)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ cur_p : loc,
        ∃ cur_s : gset Int,
        arg_k ◁ₗ (k @@ (int (size_t))) ∗
        local_cur ◁ₗ (cur_p @@ (&own (cur_s @@ (tree_t)))) ∗
        arg_t ◁ₗ (p @@ (&own (wand (cur_p ◁ₗ cur_s @@ tree_t) (s @@ (tree_t))))) ∗
        ⌜k ∈ s ↔ k ∈ cur_s⌝
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "member" ["#0", "#1"] [
      (liAllGoals (liTry (set_unfold; naive_solver liLia; liAllGoals done))),
    ]
end proof_member
end RefinedCExamples.tutorial.t11_tree_set.generated_proof_member
