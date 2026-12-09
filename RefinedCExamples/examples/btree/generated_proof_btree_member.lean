import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.btree.generated_code
import RefinedCExamples.examples.btree.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.Typing.Malloc
import RefinedCExamples.examples.btree.btree_extra
import RefinedCExamples.examples.btree.btree_extra
import RefinedCExamples.examples.btree.btree_learn
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.btree.generated_code RefinedCExamples.examples.btree.generated_spec
open RefinedCExamples.examples.btree.btree_extra RefinedCExamples.examples.btree.btree_learn
namespace RefinedCExamples.examples.btree.generated_proof_btree_member

/- Generated from [examples/btree.c]. -/
section proof_btree_member
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [btree_member]. -/
  rc_omit_unused [GlobalG GF] [MallocG GF] in
  theorem type_btree_member (global_key_index : loc)  :
    ⊢ global_key_index ◁ᵥ global_key_index @@ function_ptr type_of_key_index -∗
    typed_function (GF := GF) (impl_btree_member global_key_index) (type_of_btree_member ) := by
    start_function "btree_member" ([[[p h] m] k]) => arg_t arg_k local_i local_cur
    prepare_parameters (p h m k)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ cur_p : loc,
        ∃ cur_m : gmap Int (RefinedType GF),
        ∃ b : Bool,
        ∃ cur_h : Nat,
        ∃ min_k : Int,
        ∃ max_k : Int,
        arg_k ◁ₗ (k @@ (int (i32))) ∗
        local_i ◁ₗ uninit (it_layout i32) ∗
        local_cur ◁ₗ (cur_p @@ (&own ((BR b cur_h min_k max_k cur_m) @@ (btree_t)))) ∗
        arg_t ◁ₗ (p @@ (&own (wand (cur_p ◁ₗ  ((BR b cur_h min_k max_k cur_m) @@ (btree_t)) ) ((BRroot h m) @@ (btree_t))))) ∗
        ⌜min_k ≤ k ∧ k ≤ max_k⌝ ∗
        ⌜m[k]? = cur_m[k]?⌝
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "btree_member" ["#0", "#1"] [
      · (liUnfold btree_invariant at * <;> solve_goal),
      · (liApply btree_invariant_in_keys_not_None <;> solve_goal),
      · (liRw [list_insert_id ‹_›]),
      · (liApply btree_invariant_in_range_child <;> solve_goal),
      · (liApply btree_invariant_in_range_child <;> solve_goal),
      · (liApply btree_invariant_lookup_child <;> solve_goal),
      · (liRw [list_insert_id ‹_›, list_insert_id ‹_›] <;> solve_goal),
      · (liApply btree_invariant_in_range_child <;> solve_goal),
      · (liApply btree_invariant_in_range_child <;> solve_goal),
      · (liApply btree_invariant_lookup_child <;> solve_goal),
      · (liRw [list_insert_id ‹_›] <;> (liTry done) <;> (cases y <;> done)),
      · (liUnfold btree_invariant at * <;> solve_goal),
    ]
end proof_btree_member
end RefinedCExamples.examples.btree.generated_proof_btree_member
