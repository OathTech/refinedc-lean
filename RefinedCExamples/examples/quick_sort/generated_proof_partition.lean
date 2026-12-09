import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.quick_sort.generated_code
import RefinedCExamples.examples.quick_sort.generated_spec
import RefinedCExamples.examples.quick_sort.quick_sort_lemmas
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.quick_sort.generated_code RefinedCExamples.examples.quick_sort.generated_spec
open RefinedCExamples.examples.quick_sort.quick_sort_lemmas
namespace RefinedCExamples.examples.quick_sort.generated_proof_partition

/- Generated from [examples/quick_sort.c]. -/
section proof_partition
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [partition]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_partition  :
    ⊢ typed_function (GF := GF) impl_partition (type_of_partition ) := by
    start_function "partition" ([[[a es] lo] hi]) => arg_arr arg_lo arg_hi local_i local_key local_j
    prepare_parameters (a es lo hi)
    split_blocks ((
      <[ "#7" := iprop(
        ∃ i : Nat,
        ∃ j : Nat,
        ∃ key : Int,
        ∃ ys : List Int,
        arg_lo ◁ₗ (lo @@ (int (i32))) ∗
        arg_hi ◁ₗ (hi @@ (int (i32))) ∗
        local_i ◁ₗ (i @@ (int (i32))) ∗
        local_j ◁ₗ (j @@ (int (i32))) ∗
        local_key ◁ₗ (key @@ (int (i32))) ∗
        arg_arr ◁ₗ (a @@ (&own (array (i32) (ys at_type (int i32))))) ∗
        ⌜lo ≤ i⌝ ∗
        ⌜i ≤ j⌝ ∗
        ⌜j ≤ hi⌝ ∗
        ⌜ys.length = es.length⌝ ∗
        ⌜unchanged lo hi ys es⌝ ∗
        ⌜partitioned lo i j hi key ys⌝ ∗
        ⌜List.Perm (<[j:=key]> ys) es⌝
    )]> (
      <[ "#4" := iprop(
        ∃ i : Nat,
        ∃ j : Nat,
        ∃ key : Int,
        ∃ ys : List Int,
        arg_lo ◁ₗ (lo @@ (int (i32))) ∗
        arg_hi ◁ₗ (hi @@ (int (i32))) ∗
        local_i ◁ₗ (i @@ (int (i32))) ∗
        local_j ◁ₗ (j @@ (int (i32))) ∗
        local_key ◁ₗ (key @@ (int (i32))) ∗
        arg_arr ◁ₗ (a @@ (&own (array (i32) (ys at_type (int i32))))) ∗
        ⌜lo ≤ i⌝ ∗
        ⌜i ≤ j⌝ ∗
        ⌜j ≤ hi⌝ ∗
        ⌜ys.length = es.length⌝ ∗
        ⌜unchanged lo hi ys es⌝ ∗
        ⌜partitioned lo i j hi key ys⌝ ∗
        ⌜List.Perm (<[i:=key]> ys) es⌝
    )]> (
      <[ "#1" := iprop(
        ∃ i : Nat,
        ∃ j : Nat,
        ∃ key : Int,
        ∃ ys : List Int,
        arg_lo ◁ₗ (lo @@ (int (i32))) ∗
        arg_hi ◁ₗ (hi @@ (int (i32))) ∗
        local_i ◁ₗ (i @@ (int (i32))) ∗
        local_j ◁ₗ (j @@ (int (i32))) ∗
        local_key ◁ₗ (key @@ (int (i32))) ∗
        arg_arr ◁ₗ (a @@ (&own (array (i32) (ys at_type (int i32))))) ∗
        ⌜lo ≤ i⌝ ∗
        ⌜i ≤ j⌝ ∗
        ⌜j ≤ hi⌝ ∗
        ⌜ys.length = es.length⌝ ∗
        ⌜unchanged lo hi ys es⌝ ∗
        ⌜partitioned lo i j hi key ys⌝ ∗
        ⌜List.Perm (<[i:=key]> ys) es⌝
    )]> 
      ∅))
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "partition" ["#0", "#7", "#4", "#1"] [
      (liAllGoals (liTry simpl_insert; liTry (solve_goal; liAllGoals done))),
      (liAllGoals (liTry (solve_unchanged; liAllGoals done))),
      perm_insert_swap,
      range_forall_empty,
      (liAllGoals (liTry (liApply range_forall_extend <;> eauto <;> liConstructor <;> solve_goal; liAllGoals done))),
      (liAllGoals (liTry (liApply range_forall_insert <;> liUnfold Membership.mem <;> solve_goal; liAllGoals done))),
      (liAllGoals (liTry (liApply range_forall_insert <;> (have : i = j := by solve_goal) <;> liUnfold Membership.mem <;> solve_goal; liAllGoals done))),
    ]
end proof_partition
end RefinedCExamples.examples.quick_sort.generated_proof_partition
