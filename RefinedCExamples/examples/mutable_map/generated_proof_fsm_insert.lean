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
namespace RefinedCExamples.examples.mutable_map.generated_proof_fsm_insert

/- Generated from [examples/mutable_map.c]. -/
section proof_fsm_insert
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [fsm_insert]. -/
  -- maxHeartbeats 670000 for this theorem (the source's recipe.env): the insert's proof (fsm_invariant_insert through the rc::lemmas hole, length_filter_insert through the rc::tactics hole) closes at about 540000 heartbeats (that rung closed three times) and stops at 520000 (bisection to about 5%, 2026-12-01); 670000 is 29% above the highest stop seen
  set_option maxHeartbeats 670000 in
  rc_omit_unused [GlobalG GF] in
  theorem type_fsm_insert (global_fsm_probe global_fsm_realloc_if_necessary : loc)  :
    ⊢ global_fsm_probe ◁ᵥ global_fsm_probe @@ function_ptr type_of_fsm_probe -∗
    global_fsm_realloc_if_necessary ◁ᵥ global_fsm_realloc_if_necessary @@ function_ptr type_of_fsm_realloc_if_necessary -∗
    typed_function (GF := GF) (impl_fsm_insert global_fsm_probe global_fsm_realloc_if_necessary) (type_of_fsm_insert ) := by
    start_function "fsm_insert" ([[[[[m mp] items] count] key] ty]) => arg_m arg_key arg_value local_item local_replaced local_slot_idx
    prepare_parameters (m mp items count key ty)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "fsm_insert" ["#0"] [
      fsm_invariant_insert,
      (liAllGoals (liTry ((liRw [length_filter_insert] <;> (liTry done)); solve_goal))),
    ]
end proof_fsm_insert
end RefinedCExamples.examples.mutable_map.generated_proof_fsm_insert
