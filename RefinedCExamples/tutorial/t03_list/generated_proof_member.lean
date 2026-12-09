import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t03_list.generated_code
import RefinedCExamples.tutorial.t03_list.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.LeanSupport.List
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t03_list.generated_code RefinedCExamples.tutorial.t03_list.generated_spec
open RefinedC.LeanSupport.List
namespace RefinedCExamples.tutorial.t03_list.generated_proof_member

/- Generated from [tutorial/t03_list.c]. -/
section proof_member
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [member]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_member  :
    ⊢ typed_function (GF := GF) impl_member (type_of_member ) := by
    start_function "member" ([[l p] n]) => arg_p arg_k local_prev local_cur local_head
    prepare_parameters (l p n)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ l1 : List Int,
        ∃ pc : loc,
        arg_k ◁ₗ (n @@ (int (size_t))) ∗
        local_cur ◁ₗ uninit void* ∗
        local_head ◁ₗ uninit void* ∗
        local_prev ◁ₗ (pc @@ (&own ((l1 at_type int size_t) @@ (list_t)))) ∗
        arg_p ◁ₗ (p @@ (&own (wand (pc ◁ₗ (l1 at_type int size_t) @@ list_t) ((l at_type int size_t) @@ (list_t))))) ∗
        ⌜n ∈ l ↔ n ∈ l1⌝
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "member" ["#0", "#1"] [
      (liAllGoals (simp_all <;> omega)),
    ]
end proof_member
end RefinedCExamples.tutorial.t03_list.generated_proof_member
