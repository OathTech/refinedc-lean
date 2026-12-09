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
namespace RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_check_channels

/- Generated from [examples/scheduler/src/fdsched.c]. -/
section proof_check_channels
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [check_channels]. -/
  -- maxHeartbeats 440000 for this theorem (the source's recipe.env): the descriptor scan and its read-history obligations closes at about 350000 heartbeats (that rung closed three times) and stops at 341000 (bisection to about 5%, 2026-12-01); 440000 is 29% above the highest stop seen
  set_option maxHeartbeats 440000 in
  rc_omit_unused [GlobalG GF] in
  theorem type_check_channels (global_receive_messages : loc)  (model : (SchedulerModel GF))  (arrivals : PacketArrivals)  :
    ⊢ global_receive_messages ◁ᵥ global_receive_messages @@ function_ptr (type_of_receive_messages model arrivals) -∗
    typed_function (GF := GF) (impl_check_channels global_receive_messages) (type_of_check_channels model arrivals) := by
    start_function "check_channels" ([[[fd_state p1] t1] errno]) => arg_fds local_ch local_fd local_flag local_err
    prepare_parameters (fd_state p1 t1 errno)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ i : Nat,
        ∃ errno : Int,
        ∃ fd_state_mid : fd_sched,
        ∃ ns : List Nat,
        ∃ flag : Int,
        local_fd ◁ₗ uninit (it_layout i32) ∗
        local_err ◁ₗ uninit (it_layout i32) ∗
        local_ch ◁ₗ (i @@ (int (u64))) ∗
        arg_fds ◁ₗ (p1 @@ (&own (fd_state_mid @@ (fd_t (arrivals))))) ∗
        local_flag ◁ₗ (flag @@ (int (i32))) ∗
        (model.currReadIndex (t1 + (num_reads_for_ns ns))) ∗
        (model.isErrno errno) ∗
        ⌜fds_have_n_msgs arrivals (fd_state.input_channels.take i) ns t1⌝ ∗
        ⌜ flag = bool_to_Z (ns.any (· != 0))⌝ ∗
        ⌜checked_prefix model.identifyType arrivals t1 fd_state i ns fd_state_mid⌝ ∗
        ⌜(0 ≤ i ∧ i ≤ fd_state.input_channels.length)⌝
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "check_channels" ["#0", "#1"] [
      (all_goals simp only [checked_prefix, scan_empty] at *),
      (all_goals subst_vars),
      (all_goals try simp only [check_channels_inputs, bool_flag_positive, decide_eq_true_eq, Classical.not_not] at *),
      (all_goals first | solve_by_elim only [*, scan_reads_next, scan_state_next, flag_after_hit, flag_after_miss] | omega | (have hi : i = fd_state.input_channels.length := (by omega); simp_all only [List.take_length])),
    ]
end proof_check_channels
end RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_check_channels
