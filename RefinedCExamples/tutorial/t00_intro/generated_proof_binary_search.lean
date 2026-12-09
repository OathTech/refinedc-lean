import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t00_intro.generated_code
import RefinedCExamples.tutorial.t00_intro.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.tutorial.t00_intro.binary_search_defs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t00_intro.generated_code RefinedCExamples.tutorial.t00_intro.generated_spec
open RefinedCExamples.tutorial.t00_intro.binary_search_defs
namespace RefinedCExamples.tutorial.t00_intro.generated_proof_binary_search

/- Generated from [tutorial/t00_intro.c]. -/
section proof_binary_search
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [binary_search]. -/
  -- maxHeartbeats 450000 for this theorem (the source's recipe.env): the binary search's loop with its five rc::lemmas over must_be_in_range closes at about 360000 heartbeats (that rung closed three times) and stops at 350000 (bisection to about 5%, 2026-12-01); 450000 is 29% above the highest stop seen
  set_option maxHeartbeats 450000 in
  rc_omit_unused [GlobalG GF] in
  theorem type_binary_search  :
    ⊢ typed_function (GF := GF) impl_binary_search (type_of_binary_search ) := by
    start_function "binary_search" ([[ls x] p]) => arg_xs arg_n arg_x local_r local_l local_k
    prepare_parameters (ls x p)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ vl : Nat,
        ∃ vr : Nat,
        arg_xs ◁ₗ (p @@ (&own (array (i32) (ls at_type int i32)))) ∗
        arg_n ◁ₗ ((ls.length) @@ (int (i32))) ∗
        arg_x ◁ₗ (x @@ (int (i32))) ∗
        local_k ◁ₗ uninit (it_layout i32) ∗
        local_l ◁ₗ (vl @@ (int (i32))) ∗
        local_r ◁ₗ (vr @@ (int (i32))) ∗
        ⌜vl ≤ vr⌝ ∗
        ⌜vr ≤ ls.length⌝ ∗
        ⌜must_be_in_range ls vl vr x⌝
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "binary_search" ["#0", "#1"] [
      List.mem_of_getElem?,
      must_be_in_range_full,
      must_be_in_range_not_in,
      must_be_in_range_sorted_r,
      must_be_in_range_sorted_l,
    ]
end proof_binary_search
end RefinedCExamples.tutorial.t00_intro.generated_proof_binary_search
