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
namespace RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_check_channels_until_empty

/- Generated from [examples/scheduler/src/fdsched.c]. -/
section proof_check_channels_until_empty
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [check_channels_until_empty]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_check_channels_until_empty (global_check_channels : loc)  (model : (SchedulerModel GF))  (arrivals : PacketArrivals)  :
    ⊢ global_check_channels ◁ᵥ global_check_channels @@ function_ptr (type_of_check_channels model arrivals) -∗
    typed_function (GF := GF) (impl_check_channels_until_empty global_check_channels) (type_of_check_channels_until_empty model arrivals) := by
    start_function "check_channels_until_empty" ([[[fd_state p1] t1] errno]) => arg_fds local_err
    prepare_parameters (fd_state p1 t1 errno)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ err : Int,
        ∃ errno : Int,
        ∃ fd_state_mid : fd_sched,
        ∃ ns_list : List (List Nat),
        ∃ flag : Int,
        local_err ◁ₗ (err @@ (int (i32))) ∗
        arg_fds ◁ₗ (p1 @@ (&own (fd_state_mid @@ (fd_t (arrivals))))) ∗
        ⌜0 ≤ err⌝ ∗
        (model.currReadIndex (t1 + (num_reads_for_ns_list ns_list))) ∗
        (model.isErrno errno) ∗
        ⌜if (decide (err = 0)) then fds_have_ns_list_msgs_done arrivals (fd_state.input_channels) ns_list t1 else fds_have_ns_list_msgs arrivals (fd_state.input_channels) ns_list t1⌝ ∗
        ⌜fd_state_mid = check_channels_until_empty_func model.identifyType arrivals t1 fd_state ns_list⌝
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "check_channels_until_empty" ["#0", "#1"] [
      (liAllGoals (first | exact bool_flag_ge_zero _ | exact (round_snoc ..).symm | apply record_first; assumption | apply record_round <;> first | assumption | apply reads_on_original_channels; assumption | exact unfinished_history (by assumption) (by assumption))),
    ]
end proof_check_channels_until_empty
end RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_check_channels_until_empty
