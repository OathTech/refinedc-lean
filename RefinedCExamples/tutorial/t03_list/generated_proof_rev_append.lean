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
namespace RefinedCExamples.tutorial.t03_list.generated_proof_rev_append

/- Generated from [tutorial/t03_list.c]. -/
section proof_rev_append
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [rev_append]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_rev_append  :
    ⊢ typed_function (GF := GF) impl_rev_append (type_of_rev_append ) := by
    start_function "rev_append" ([[p l1] l2]) => arg_l1 arg_l2 local_cur local_cur_tail
    prepare_parameters (p l1 l2)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ l1_prefix : List (RefinedType GF),
        ∃ l1_suffix : List (RefinedType GF),
        ∃ cur_l2 : List (RefinedType GF),
        local_cur_tail ◁ₗ uninit void* ∗
        local_cur ◁ₗ (l1_suffix @@ (list_t)) ∗
        arg_l2 ◁ₗ (p @@ (&own (cur_l2 @@ (list_t)))) ∗
        arg_l1 ◁ₗ (uninit (void*)) ∗
        ⌜cur_l2 = l1_prefix ++ l2⌝ ∗
        ⌜l1 = l1_prefix.reverse ++ l1_suffix⌝
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "rev_append" ["#0", "#1"]
end proof_rev_append
end RefinedCExamples.tutorial.t03_list.generated_proof_rev_append
