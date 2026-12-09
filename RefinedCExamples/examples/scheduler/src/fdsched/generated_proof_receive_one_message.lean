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
namespace RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_receive_one_message

/- Generated from [examples/scheduler/src/fdsched.c]. -/
section proof_receive_one_message
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [receive_one_message]. -/
  -- maxHeartbeats 250000 for this theorem (the source's recipe.env): the message loop's read and enqueue calls closes at about 200000 heartbeats (that rung closed three times) and stops at 195000 (bisection to about 5%, 2026-12-01); 250000 is 28% above the highest stop seen
  set_option maxHeartbeats 250000 in
  rc_omit_unused [GlobalG GF] in
  theorem type_receive_one_message (global_free global_npfp_enqueue global_read global_xmalloc : loc)  (model : (SchedulerModel GF))  (arrivals : PacketArrivals)  :
    ⊢ global_free ◁ᵥ global_free @@ function_ptr type_of_free -∗
    global_npfp_enqueue ◁ᵥ global_npfp_enqueue @@ function_ptr (type_of_npfp_enqueue model arrivals) -∗
    global_read ◁ᵥ global_read @@ function_ptr (type_of_read model arrivals) -∗
    global_xmalloc ◁ᵥ global_xmalloc @@ function_ptr type_of_xmalloc -∗
    typed_function (GF := GF) (impl_receive_one_message global_free global_npfp_enqueue global_read global_xmalloc) (type_of_receive_one_message model arrivals) := by
    start_function "receive_one_message" ([[[[fd_state p1] fd] t1] errno]) => arg_fds arg_fd local_msg local_n
    prepare_parameters (fd_state p1 fd t1 errno)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "receive_one_message" ["#0"]
end proof_receive_one_message
end RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_receive_one_message
