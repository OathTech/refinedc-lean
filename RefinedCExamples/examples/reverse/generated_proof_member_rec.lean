import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.reverse.generated_code
import RefinedCExamples.examples.reverse.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.LeanSupport.List
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.reverse.generated_code RefinedCExamples.examples.reverse.generated_spec
open RefinedC.LeanSupport.List
namespace RefinedCExamples.examples.reverse.generated_proof_member_rec

/- Generated from [examples/reverse.c]. -/
section proof_member_rec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [member_rec]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_member_rec (global_member_rec : loc)  :
    ⊢ global_member_rec ◁ᵥ global_member_rec @@ function_ptr type_of_member_rec -∗
    typed_function (GF := GF) (impl_member_rec global_member_rec) (type_of_member_rec ) := by
    start_function "member_rec" ([[l p] n]) => arg_p arg_k local_head
    prepare_parameters (l p n)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "member_rec" ["#0"] [
      (liAllGoals (liTry set_solver)),
    ]
end proof_member_rec
end RefinedCExamples.examples.reverse.generated_proof_member_rec
