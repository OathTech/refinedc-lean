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
namespace RefinedCExamples.tutorial.t08_tree.generated_proof_smember

/- Generated from [tutorial/t08_tree.c]. -/
section proof_smember
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [smember]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_smember (global_member : loc)  :
    ⊢ global_member ◁ᵥ global_member @@ function_ptr type_of_member -∗
    typed_function (GF := GF) (impl_smember global_member) (type_of_smember ) := by
    start_function "smember" ([[p s] k]) => arg_t arg_k
    prepare_parameters (p s k)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "smember" ["#0"] [
      (liAllGoals (liTry (etrans; [done|]; symmetry; liApply tree_rel_member; liAllGoals done))),
    ]
end proof_smember
end RefinedCExamples.tutorial.t08_tree.generated_proof_smember
