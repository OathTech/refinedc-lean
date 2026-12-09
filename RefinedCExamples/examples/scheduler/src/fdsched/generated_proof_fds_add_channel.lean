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
namespace RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_fds_add_channel

/- Generated from [examples/scheduler/src/fdsched.c]. -/
section proof_fds_add_channel
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [fds_add_channel]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_fds_add_channel (global_fcntl : loc)  (arrivals : PacketArrivals)  :
    ⊢ global_fcntl ◁ᵥ global_fcntl @@ function_ptr type_of_fcntl -∗
    typed_function (GF := GF) (impl_fds_add_channel global_fcntl) (type_of_fds_add_channel arrivals) := by
    start_function "fds_add_channel" ([[fd_state p] fd]) => arg_fds arg_fd local_err
    prepare_parameters (fd_state p fd)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "fds_add_channel" ["#0"] [
      (liAllGoals (liTry (apply append_to_initialized_prefix; assumption))),
    ]
end proof_fds_add_channel
end RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_fds_add_channel
