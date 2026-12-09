import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.VerifyThis2021.challenge1.generated_code
import RefinedCExamples.examples.VerifyThis2021.challenge1.generated_spec
import RefinedCExamples.examples.VerifyThis2021.challenge1.challenge1_lemmas
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.VerifyThis2021.challenge1.generated_code RefinedCExamples.examples.VerifyThis2021.challenge1.generated_spec
open RefinedCExamples.examples.VerifyThis2021.challenge1.challenge1_lemmas
namespace RefinedCExamples.examples.VerifyThis2021.challenge1.generated_proof_next

/- Generated from [examples/VerifyThis2021/challenge1.c]. -/
section proof_next
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [next]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_next  :
    ⊢ typed_function (GF := GF) impl_next (type_of_next ) := by
    start_function "next" ([A p]) => arg_A arg_size local_i local_temp local_j
    prepare_parameters (A p)
    split_blocks ((
      <[ "#8" := iprop(
        ∃ Acur : List Int,
        ∃ i : Int,
        ∃ j : Int,
        ∃ s : Nat,
        arg_size ◁ₗ ((A.length) @@ (int (i32))) ∗
        local_temp ◁ₗ uninit (it_layout i32) ∗
        arg_A ◁ₗ (p @@ (&own (array (i32) (Acur at_type int i32)))) ∗
        local_i ◁ₗ (i @@ (int (i32))) ∗
        local_j ◁ₗ (j @@ (int (i32))) ∗
        ⌜Acur.length = A.length⌝ ∗
        ⌜A.length ≤ max_int i32⌝ ∗
        ⌜next_start s A⌝ ∗
        ⌜0 < i ∧ i ≤ j + 1⌝ ∗
        ⌜s ≤ i⌝ ∗
        ⌜j < A.length⌝ ∗
        ⌜next_partial_swap s i.toNat j.toNat Acur A⌝
    )]> (
      <[ "#5" := iprop(
        ∃ Acur : List Int,
        ∃ i : Int,
        ∃ j : Int,
        arg_size ◁ₗ ((A.length) @@ (int (i32))) ∗
        local_temp ◁ₗ uninit (it_layout i32) ∗
        arg_A ◁ₗ (p @@ (&own (array (i32) (Acur at_type int i32)))) ∗
        local_i ◁ₗ (i @@ (int (i32))) ∗
        local_j ◁ₗ (j @@ (int (i32))) ∗
        ⌜Acur.length = A.length⌝ ∗
        ⌜A.length ≤ max_int i32⌝ ∗
        ⌜0 < i ∧ i < A.length⌝ ∗
        ⌜i ≤ j ∧ j < A.length⌝ ∗
        ⌜∃ e, next_end i.toNat e A ∧ e ≤ j⌝ ∗
        ⌜next_start i.toNat A⌝ ∗
        ⌜Acur = A⌝
    )]> (
      <[ "#1" := iprop(
        ∃ Acur : List Int,
        ∃ i : Int,
        arg_size ◁ₗ ((A.length) @@ (int (i32))) ∗
        local_temp ◁ₗ uninit (it_layout i32) ∗
        local_j ◁ₗ uninit (it_layout i32) ∗
        arg_A ◁ₗ (p @@ (&own (array (i32) (Acur at_type int i32)))) ∗
        local_i ◁ₗ (i @@ (int (i32))) ∗
        ⌜Acur.length = A.length⌝ ∗
        ⌜A.length ≤ max_int i32⌝ ∗
        ⌜0 ≤ i ∧ i < A.length⌝ ∗
        ⌜Sorted (· ≥ ·) (A.drop i.toNat)⌝ ∗
        ⌜Acur = A⌝
    )]> 
      ∅))
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "next" ["#0", "#8", "#5", "#1"] [
      (liAllGoals (liTry (liApply next_perm_implies_perm))),
      (liAllGoals (liTry (liApply next_perm_end; destruct i; liAllGoals done))),
      (liAllGoals (liTry (liApply next_perm_next; solve_goal; liAllGoals done))),
      (liAllGoals (liTry (liApply Sorted_small; solve_goal; liAllGoals done))),
      (liAllGoals (liTry (liApply NPSStep; liTry (liApply next_partial_swap_mono;[done|..]); liTry liLia; liTry done; rewrite Z2Nat.inj_add ?Nat.sub_1_r -?Nat.add_pred_r/= ?Nat.add_0_r ?Nat.succ_pred;[|lia..]))),
      (liAllGoals (liTry (liApply NPSBase => //; liTry liLia; have <-: Z.to_nat j = e; [ by have := next_end_gt (Z.to_nat j) _ _ _ _ _ ltac:(done) ltac:(done) ltac:(done); lia|]))),
      (liAllGoals (liTry (liApply swap_intro; liAllGoals done))),
      (liAllGoals (liTry (eexists _, _; liAllGoals done))),
      (liAllGoals (liTry (destruct (decide (i = j)); [ | lia]; subst; have := (next_start_lt _ _ _ _ ltac:(done) ltac:(done) ltac:(done)); lia; liAllGoals done))),
      (liAllGoals (liTry (eexists _; split; [done|]; destruct (decide (e = Z.to_nat j)); [subst |lia]; change (Z.to_nat 1) with 1%nat in *; revert select (next_end _ _ _) => -[?]; naive_solver lia; liAllGoals done))),
      (liAllGoals (liTry (erewrite drop_S => //; rewrite Nat.sub_1_r Nat.succ_pred; [|lia]; liApply Sorted_cons => //; erewrite drop_S => //; by constructor; liAllGoals done))),
      (liAllGoals (liTry (have [//|e ?] := next_end_exists (Z.to_nat i) A _ _ ltac:(done) ltac:(done); eexists _; split; [done| by liApply next_end_upper]; liAllGoals done))),
    ]
end proof_next
end RefinedCExamples.examples.VerifyThis2021.challenge1.generated_proof_next
