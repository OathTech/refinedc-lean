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
namespace RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_npfp_enqueue

/- Generated from [examples/scheduler/src/fdsched.c]. -/
section proof_npfp_enqueue
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [npfp_enqueue]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_npfp_enqueue (global_message_identify_type global_message_queue_add global_priority_level_set : loc)  (model : (SchedulerModel GF))  (arrivals : PacketArrivals)  :
    ⊢ global_message_identify_type ◁ᵥ global_message_identify_type @@ function_ptr (type_of_message_identify_type model arrivals) -∗
    global_message_queue_add ◁ᵥ global_message_queue_add @@ function_ptr (type_of_message_queue_add arrivals) -∗
    global_priority_level_set ◁ᵥ global_priority_level_set @@ function_ptr type_of_priority_level_set -∗
    typed_function (GF := GF) (impl_npfp_enqueue global_message_identify_type global_message_queue_add global_priority_level_set) (type_of_npfp_enqueue model arrivals) := by
    start_function "npfp_enqueue" ([[[[m_len l1] l2] sched_state] id]) => arg_sched arg_msg local_msg_prio
    prepare_parameters (m_len l1 l2 sched_state id)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "npfp_enqueue" ["#0"] [
      (all_goals (first | with_reducible exact model.bounded.lt_succ _ | skip)),
      (all_goals (first | (with_reducible change (_ : Int) < num_priorities); change (_ : Int) < 256; omega | skip)),
      (all_goals (simp_all only [npfp_enqueue_func, update_msg_type, set_msg_type, get_priority, Option.getD_some, add_msg_to_scheduler])),
      (all_goals (first | with_reducible exact npfp_enqueue_add_msg_to_q1 _ _ _ _ rfl | apply add_msg_to_q_lookup <;> assumption | with_reducible exact npfp_enqueue_create_bitmap_addmsg _ _ _ _ rfl | (apply npfp_enqueue_create_bitmap_addmsg2 _ _ _ _ rfl; exact (List.getElem?_eq_some_iff.mp (by assumption)).1))),
    ]
end proof_npfp_enqueue
end RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_npfp_enqueue
