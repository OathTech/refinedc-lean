import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t09_switch.generated_code
import RefinedCExamples.tutorial.t09_switch.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t09_switch.generated_code RefinedCExamples.tutorial.t09_switch.generated_spec
namespace RefinedCExamples.tutorial.t09_switch.generated_proof_duffs_identity

/- Generated from [tutorial/t09_switch.c]. -/
section proof_duffs_identity
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [duffs_identity]. -/
  -- maxHeartbeats 490000 for this theorem (the source's recipe.env): Duff's device (the do-while with its invariant entered from four case labels, the switch's case conjunction) closes at about 390000 heartbeats (that rung closed three times) and stops at 380000 (bisection to about 5%, 2026-12-01); 490000 is 29% above the highest stop seen
  set_option maxHeartbeats 490000 in
  rc_omit_unused [GlobalG GF] in
  theorem type_duffs_identity  :
    ⊢ typed_function (GF := GF) impl_duffs_identity (type_of_duffs_identity ) := by
    start_function "duffs_identity" (i) => arg_i local_o local_n
    prepare_parameters (i)
    split_blocks ((
      <[ "#5" := iprop(
        ∃ n : Int,
        arg_i ◁ₗ (i @@ (int (i32))) ∗
        local_n ◁ₗ (n @@ (int (i32))) ∗
        local_o ◁ₗ ((i - 4 * n) @@ (int (i32))) ∗
        ⌜0 ≤ n⌝
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "duffs_identity" ["#0", "#5"]
end proof_duffs_identity
end RefinedCExamples.tutorial.t09_switch.generated_proof_duffs_identity
