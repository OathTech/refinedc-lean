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
namespace RefinedCExamples.examples.mutable_map.generated_proof_fsm_probe

/- Generated from [examples/mutable_map.c]. -/
section proof_fsm_probe
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [fsm_probe]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_fsm_probe (global_fsm_slot_for_key : loc)  :
    ⊢ global_fsm_slot_for_key ◁ᵥ global_fsm_slot_for_key @@ function_ptr type_of_fsm_slot_for_key -∗
    typed_function (GF := GF) (impl_fsm_probe global_fsm_slot_for_key) (type_of_fsm_probe ) := by
    start_function "fsm_probe" ([[[[m mp] items] key] count]) => arg_m arg_key local_slot_idx
    prepare_parameters (m mp items key count)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ offset : Nat,
        arg_m ◁ₗ (m @@ (&own (((mp, items, count)) @@ (fixed_size_map)))) ∗
        arg_key ◁ₗ (key @@ (int (size_t))) ∗
        local_slot_idx ◁ₗ ((rotate_nat_add (slot_for_key_ref key items.length) offset items.length) @@ (int (size_t))) ∗
        ⌜probe_ref_go key ((items.rotateLeft (slot_for_key_ref key items.length)).take offset) = none⌝ ∗
        ⌜∃ x, items[rotate_nat_add (slot_for_key_ref key items.length) offset items.length]? = some x⌝
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "fsm_probe" ["#0", "#1"] [
      lookup_lt_is_Some_2,
      (liAllGoals (liTry (liEexists <;> liSplit <;> (liTry done) <;> liApply probe_ref_take_Some <;> naive_solver <;> done))),
      (liAllGoals (liTry (liApply probe_ref_go_next_take <;> (liTry done) <;> intros <;> (liTry liOmega) <;> solve_goal <;> done))),
    ]
end proof_fsm_probe
end RefinedCExamples.examples.mutable_map.generated_proof_fsm_probe
