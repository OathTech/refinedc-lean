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
namespace RefinedCExamples.examples.mutable_map.generated_proof_fsm_init

/- Generated from [examples/mutable_map.c]. -/
section proof_fsm_init
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [fsm_init]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_fsm_init (global_xmalloc : loc)  :
    ⊢ global_xmalloc ◁ᵥ global_xmalloc @@ function_ptr type_of_xmalloc -∗
    typed_function (GF := GF) (impl_fsm_init global_xmalloc) (type_of_fsm_init ) := by
    start_function "fsm_init" ([m len]) => arg_m arg_len local_i local_storage
    prepare_parameters (m len)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ i : Nat,
        arg_len ◁ₗ (len @@ (int (size_t))) ∗
        local_storage ◁ₗ uninit void* ∗
        local_i ◁ₗ (i @@ (int (size_t))) ∗
        arg_m ◁ₗ (m @@ (&own (struct (struct_fixed_size_map) [ ty_of_rty (&own (malloced (ly_size struct_item * len) (array (struct_item) ((List.replicate i item_ref.Empty at_type item) ++ List.replicate (len - i) (uninit struct_item))))) , len @@ (int (size_t)) , len @@ (int (size_t)) ]))) ∗
        ⌜(i : Int) ≤ len⌝
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "fsm_init" ["#0", "#1"] [
      fsm_invariant_init,
      (liAllGoals (liTry (liApply list_subequiv_split; solve_goal; liAllGoals done))),
      (liAllGoals (liTry (liRw [length_filter_replicate_True] <;> solve_goal <;> done))),
      (liAllGoals (liTry (liRw [show len - i = 0 by liOmega, List.replicate_zero] <;> solve_goal <;> done))),
    ]
end proof_fsm_init
end RefinedCExamples.examples.mutable_map.generated_proof_fsm_init
