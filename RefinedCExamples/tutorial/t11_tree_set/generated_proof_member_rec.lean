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
namespace RefinedCExamples.tutorial.t11_tree_set.generated_proof_member_rec

/- Generated from [tutorial/t11_tree_set.c]. -/
section proof_member_rec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [member_rec]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_member_rec (global_member_rec : loc)  :
    ⊢ global_member_rec ◁ᵥ global_member_rec @@ function_ptr type_of_member_rec -∗
    typed_function (GF := GF) (impl_member_rec global_member_rec) (type_of_member_rec ) := by
    start_function "member_rec" ([[p s] k]) => arg_t arg_k
    prepare_parameters (p s k)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "member_rec" ["#0"] [
      (liAllGoals (liTry (set_unfold; naive_solver liLia; liAllGoals done))),
    ]
end proof_member_rec
end RefinedCExamples.tutorial.t11_tree_set.generated_proof_member_rec
