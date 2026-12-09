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
namespace RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_receive_messages

/- Generated from [examples/scheduler/src/fdsched.c]. -/
section proof_receive_messages
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [receive_messages]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_receive_messages (global___builtin_errno global_receive_one_message : loc)  (model : (SchedulerModel GF))  (arrivals : PacketArrivals)  :
    ⊢ global___builtin_errno ◁ᵥ global___builtin_errno @@ function_ptr (type_of___builtin_errno model) -∗
    global_receive_one_message ◁ᵥ global_receive_one_message @@ function_ptr (type_of_receive_one_message model arrivals) -∗
    typed_function (GF := GF) (impl_receive_messages global___builtin_errno global_receive_one_message) (type_of_receive_messages model arrivals) := by
    start_function "receive_messages" ([[[[fd_state p1] fd] t1] errno]) => arg_fds arg_fd local_err local_non_empty
    prepare_parameters (fd_state p1 fd t1 errno)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ i : Nat,
        ∃ err : Int,
        ∃ flag : Int,
        ∃ fd_state_mid : fd_sched,
        ∃ n : Int,
        arg_fd ◁ₗ (fd @@ (int (i32))) ∗
        local_err ◁ₗ (err @@ (int (i32))) ∗
        arg_fds ◁ₗ (p1 @@ (&own (fd_state_mid @@ (fd_t (arrivals))))) ∗
        local_non_empty ◁ₗ (flag @@ (int (i32))) ∗
        (model.currReadIndex (t1 + (i + 1))) ∗
        ⌜err = receive_status (arrivals.packetArrivals fd (t1 + i)).isSome⌝ ∗
        ⌜ flag = if (decide (i = 0)) then bool_to_Z (decide (err = 0)) else 1⌝ ∗
        ⌜fd_state_mid = receive_n_messages_func model.identifyType arrivals t1 fd fd_state (i + 1)⌝ ∗
        (model.isErrno n) ∗
        ⌜if (arrivals.packetArrivals fd (t1 + i)).isSome then True else n = 80⌝ ∗
        ⌜fd_has_at_least_n_msgs arrivals fd i t1⌝
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "receive_messages" ["#0", "#1"] [
      (liAllGoals (first | exact first_reads | apply next_read <;> assumption | exact receive_step_eq (n := 0))),
    ]
end proof_receive_messages
end RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_receive_messages
