import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t07_arrays.generated_code
import RefinedCExamples.tutorial.t07_arrays.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.tutorial.t07_arrays.t07_arrays_extra
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t07_arrays.generated_code RefinedCExamples.tutorial.t07_arrays.generated_spec
open RefinedCExamples.tutorial.t07_arrays.t07_arrays_extra
namespace RefinedCExamples.tutorial.t07_arrays.generated_proof_min_array

/- Generated from [tutorial/t07_arrays.c]. -/
section proof_min_array
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [min_array]. -/
  -- maxHeartbeats 220000 for this theorem (the source's recipe.env): the loop's proof (the rc::lemmas and rc::tactics items over the array) closes at about 175000 heartbeats (that rung closed three times) and stops at 170000 (bisection to about 5%, 2026-12-01); 220000 is 29% above the highest stop seen
  set_option maxHeartbeats 220000 in
  rc_omit_unused [GlobalG GF] in
  theorem type_min_array  :
    ⊢ typed_function (GF := GF) impl_min_array (type_of_min_array ) := by
    start_function "min_array" ([[ar elts] n]) => arg_ar arg_n local_i local_res
    prepare_parameters (ar elts n)
    split_blocks ((
      <[ "#2" := iprop(
        ∃ res : Nat,
        ∃ i : Nat,
        arg_ar ◁ₗ (ar @@ (&own (array (i32) (elts at_type (int i32))))) ∗
        arg_n ◁ₗ (n @@ (int (i32))) ∗
        local_res ◁ₗ (res @@ (int (i32))) ∗
        local_i ◁ₗ (i @@ (int (i32))) ∗
        ⌜i ≤ n⌝ ∗
        ⌜res < min i n⌝ ∗
        ⌜n ≤ elts.length⌝ ∗
        ⌜index_of_min_list_Z (elts.take i) res⌝
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "min_array" ["#0", "#2"] [
      index_of_min_list_Z_take_1,
      index_of_min_list_Z_take_last,
      index_of_min_list_Z_take_not_last,
      (liAllGoals (liTry ((have : i = n := by liOmega); solve_goal))),
    ]
end proof_min_array
end RefinedCExamples.tutorial.t07_arrays.generated_proof_min_array
