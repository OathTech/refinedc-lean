import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.mutable_map.generated_code
import RefinedCExamples.examples.mutable_map.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.Typing.Malloc
import RefinedCExamples.examples.mutable_map.mutable_map_extra
import RefinedCExamples.examples.mutable_map.mutable_map_addition
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.mutable_map.generated_code RefinedCExamples.examples.mutable_map.generated_spec
open RefinedCExamples.examples.mutable_map.mutable_map_extra RefinedCExamples.examples.mutable_map.mutable_map_addition
namespace RefinedCExamples.examples.mutable_map.generated_proof_fsm_realloc_if_necessary

/- Generated from [examples/mutable_map.c]. -/
section proof_fsm_realloc_if_necessary
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [fsm_realloc_if_necessary]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_fsm_realloc_if_necessary (global_compute_min_count global_free global_fsm_init global_fsm_insert : loc)  :
    ⊢ global_compute_min_count ◁ᵥ global_compute_min_count @@ function_ptr type_of_compute_min_count -∗
    global_free ◁ᵥ global_free @@ function_ptr type_of_free -∗
    global_fsm_init ◁ᵥ global_fsm_init @@ function_ptr type_of_fsm_init -∗
    global_fsm_insert ◁ᵥ global_fsm_insert @@ function_ptr type_of_fsm_insert -∗
    typed_function (GF := GF) (impl_fsm_realloc_if_necessary global_compute_min_count global_free global_fsm_init global_fsm_insert) (type_of_fsm_realloc_if_necessary ) := by
    start_function "fsm_realloc_if_necessary" ([[[m items] count] mp]) => arg_m local_i local_m2 local_new_len
    prepare_parameters (m items count mp)
    split_blocks ((
      <[ "#3" := iprop(
        ∃ i : Nat,
        ∃ items2 : List (item_ref GF),
        ∃ count2 : Nat,
        local_new_len ◁ₗ uninit (it_layout size_t) ∗
        local_i ◁ₗ (i @@ (int (size_t))) ∗
        arg_m ◁ₗ (m @@ (&own (struct (struct_fixed_size_map) [ ty_of_rty (&own (malloced (ly_size struct_item * items.length) (array (struct_item) (List.replicate i (uninit struct_item) ++ (items.drop i at_type item))))) , ty_of_rty (int (size_t)) , (items.length) @@ (int (size_t)) ]))) ∗
        local_m2 ◁ₗ (((fsm_copy_entries items i, items2, count2)) @@ (fixed_size_map)) ∗
        ⌜(count : Int) + items.length - i < count2⌝ ∗
        ⌜(i : Int) ≤ items.length⌝ ∗
        ⌜0 < (count : Int)⌝ ∗
        ⌜(items.length : Int) * 2 ≤ items2.length⌝ ∗
        ⌜fsm_invariant mp items⌝ ∗
        ⌜ly_size struct_item * items.length ≤ max_int size_t⌝
    )]> (
      <[ "#11" := iprop(
        arg_m ◁ₗ (m @@ (&own ((mp, items, count) @@ (fixed_size_map)))) ∗
        local_i ◁ₗ uninit (it_layout size_t) ∗
        local_m2 ◁ₗ uninit (layout_of struct_fixed_size_map) ∗
        local_new_len ◁ₗ uninit (it_layout size_t)
    )]> 
      ∅)
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "fsm_realloc_if_necessary" ["#0", "#3", "#11"] [
      (liAllGoals (liTry (liExists items.length <;> (liTry liConstructor) <;> (liTry liRw [List.drop_of_length_le]) <;> solve_goal <;> done))),
      (liAllGoals (liTry (liExact ‹fsm_invariant _ _›))),
      (liAllGoals (liTry (liApply fsm_copy_entries_not_add; solve_goal; liAllGoals done))),
      (liAllGoals (liTry (liApply fsm_copy_entries_add; solve_goal; liAllGoals done))),
      (liAllGoals (liTry (liApply fsm_copy_entries_id; solve_goal; liAllGoals done))),
      (liAllGoals (liTry (liApply list_subequiv_split <;> liFirst | (solve_goal; done) | (normalize_and_simpl_goal <;> (liTry solve_goal) <;> liCongr 1 <;> solve_goal <;> done)))),
    ]
end proof_fsm_realloc_if_necessary
end RefinedCExamples.examples.mutable_map.generated_proof_fsm_realloc_if_necessary
