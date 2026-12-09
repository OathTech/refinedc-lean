import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.scheduler.src.fdsched.generated_code
import RefinedCExamples.examples.scheduler.src.fdsched.generated_spec
import RefinedCExamples.examples.scheduler.src.fdsched.scheduler_interface
import RefinedCExamples.examples.scheduler.src.fdsched.basic_definitions
import RefinedCExamples.examples.scheduler.src.fdsched.message_extra
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.scheduler.src.fdsched.priority_extra
import RefinedCExamples.examples.scheduler.src.fdsched.scheduler_extra
import RefinedCExamples.examples.scheduler.src.fdsched.fdsched_extra
import RefinedCExamples.examples.scheduler.src.fdsched.fdsched_extra
import RefinedCExamples.examples.scheduler.src.fdsched.basic_definitions
import RefinedC.Typing.Malloc
import RefinedCExamples.examples.scheduler.src.fdsched.fdsched_extra
import RefinedCExamples.examples.scheduler.src.fdsched.priority_proof
import RefinedCExamples.examples.scheduler.src.fdsched.priority_addition
import RefinedCExamples.examples.scheduler.src.fdsched.scheduler_addition
import RefinedCExamples.examples.scheduler.src.fdsched.fdsched_proof
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.scheduler.src.fdsched.generated_code RefinedCExamples.examples.scheduler.src.fdsched.generated_spec
open RefinedCExamples.examples.scheduler.src.fdsched.scheduler_interface RefinedCExamples.examples.scheduler.src.fdsched.basic_definitions RefinedCExamples.examples.scheduler.src.fdsched.message_extra RefinedCExamples.examples.scheduler.src.fdsched.priority_extra RefinedCExamples.examples.scheduler.src.fdsched.scheduler_extra RefinedCExamples.examples.scheduler.src.fdsched.fdsched_extra RefinedCExamples.examples.scheduler.src.fdsched.priority_proof RefinedCExamples.examples.scheduler.src.fdsched.priority_addition RefinedCExamples.examples.scheduler.src.fdsched.scheduler_addition RefinedCExamples.examples.scheduler.src.fdsched.fdsched_proof
namespace RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_npfp_dequeue

/- Generated from [examples/scheduler/src/fdsched.c]. -/
section proof_npfp_dequeue
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [npfp_dequeue]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_npfp_dequeue (global_highest_pending_priority global_message_queue_empty global_message_queue_remove global_priority_level_clear global_priority_search_none_found : loc)  (arrivals : PacketArrivals)  :
    ⊢ global_highest_pending_priority ◁ᵥ global_highest_pending_priority @@ function_ptr type_of_highest_pending_priority -∗
    global_message_queue_empty ◁ᵥ global_message_queue_empty @@ function_ptr (type_of_message_queue_empty arrivals) -∗
    global_message_queue_remove ◁ᵥ global_message_queue_remove @@ function_ptr (type_of_message_queue_remove arrivals) -∗
    global_priority_level_clear ◁ᵥ global_priority_level_clear @@ function_ptr type_of_priority_level_clear -∗
    global_priority_search_none_found ◁ᵥ global_priority_search_none_found @@ function_ptr type_of_priority_search_none_found -∗
    typed_function (GF := GF) (impl_npfp_dequeue global_highest_pending_priority global_message_queue_empty global_message_queue_remove global_priority_level_clear global_priority_search_none_found) (type_of_npfp_dequeue arrivals) := by
    start_function "npfp_dequeue" ([l1 sched_state]) => arg_sched local_msg local_top_prio
    prepare_parameters (l1 sched_state)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "npfp_dequeue" ["#0"] [
      (all_goals solve_by_elim only [*, Int.le_of_not_gt, npfp_dequeue_nonempty, get_highest_prio_msg_is_head, npfp_dequeue_qs_equiv, npfp_dequeue_head_tail, npfp_dequeue_create_bitmap_equiv, npfp_dequeue_create_bitmap_false, npfp_dequeue_bitmap_unchanged]),
    ]
end proof_npfp_dequeue
end RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_npfp_dequeue
