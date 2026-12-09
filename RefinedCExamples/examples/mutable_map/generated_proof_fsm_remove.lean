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
namespace RefinedCExamples.examples.mutable_map.generated_proof_fsm_remove

/- Generated from [examples/mutable_map.c]. -/
section proof_fsm_remove
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [fsm_remove]. -/
  -- maxHeartbeats 330000 for this theorem (the source's recipe.env): the remove's proof (fsm_invariant_delete, length_filter_insert) closes at about 270000 heartbeats (that rung closed three times) and stops at 260000 (bisection to about 5%, 2026-12-01); 330000 is 27% above the highest stop seen
  set_option maxHeartbeats 330000 in
  rc_omit_unused [GlobalG GF] in
  theorem type_fsm_remove (global_fsm_probe : loc)  :
    ⊢ global_fsm_probe ◁ᵥ global_fsm_probe @@ function_ptr type_of_fsm_probe -∗
    typed_function (GF := GF) (impl_fsm_remove global_fsm_probe) (type_of_fsm_remove ) := by
    start_function "fsm_remove" ([[[[m mp] items] count] key]) => arg_m arg_key local_item local_removed local_slot_idx
    prepare_parameters (m mp items count key)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "fsm_remove" ["#0"] [
      fsm_invariant_delete,
      (liAllGoals (liTry ((liRw [length_filter_insert] <;> (liTry done)); solve_goal))),
    ]
end proof_fsm_remove
end RefinedCExamples.examples.mutable_map.generated_proof_fsm_remove
