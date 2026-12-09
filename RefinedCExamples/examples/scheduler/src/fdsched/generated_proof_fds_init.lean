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
namespace RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_fds_init

/- Generated from [examples/scheduler/src/fdsched.c]. -/
section proof_fds_init
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [fds_init]. -/
  -- maxHeartbeats 520000 for this theorem (the source's recipe.env): typing both table initialization loops and their prefix obligations closes at about 420000 heartbeats (that rung closed three times) and stops at 402000 (bisection to about 5%, 2026-12-01); 520000 is 29% above the highest stop seen
  set_option maxHeartbeats 520000 in
  rc_omit_unused [GlobalG GF] in
  theorem type_fds_init (global_nop_callback global_prio_level_init : loc)  (arrivals : PacketArrivals)  :
    ⊢ global_nop_callback ◁ᵥ global_nop_callback @@ function_ptr (type_of_nop_callback arrivals) -∗
    global_prio_level_init ◁ᵥ global_prio_level_init @@ function_ptr type_of_prio_level_init -∗
    typed_function (GF := GF) (impl_fds_init global_nop_callback global_prio_level_init) (type_of_fds_init arrivals) := by
    start_function "fds_init" ([_fds_refn p]) => arg_fds local_prio local_typ
    prepare_parameters (_fds_refn p)
    split_blocks ((
      <[ "#4" := iprop(
        ∃ priority : Int,
        local_typ ◁ₗ uninit (it_layout i32) ∗
        local_prio ◁ₗ (priority @@ (int (i32))) ∗
        arg_fds ◁ₗ (p @@ (&own (struct (struct_fd_scheduler) [ uninit (mk_array_layout i32 16) , (0) @@ (int (u64)) , struct (struct_npfp_scheduler) [ array (layout_of struct_callback) (initial_callbacks byte_table_size at_type (callback_t arrivals)) , array_p (struct_message_queue) (initial_queues priority.toNat at_type (message_queue arrivals)) (byte_table_size) , (empty_prio_bitmap) @@ (prio_bitmap_t) ] ]))) ∗
        ⌜0 ≤ priority ∧ priority ≤ num_priorities⌝
    )]> (
      <[ "#1" := iprop(
        ∃ i : Int,
        local_prio ◁ₗ uninit (it_layout i32) ∗
        local_typ ◁ₗ (i @@ (int (i32))) ∗
        arg_fds ◁ₗ (p @@ (&own (struct (struct_fd_scheduler) [ uninit (mk_array_layout i32 16) , (0) @@ (int (u64)) , struct (struct_npfp_scheduler) [ array_p (layout_of struct_callback) (initial_callbacks i.toNat at_type (callback_t arrivals)) (byte_table_size) , uninit (mk_array_layout struct_message_queue byte_table_size) , (empty_prio_bitmap) @@ (prio_bitmap_t) ] ]))) ∗
        ⌜0 ≤ i ∧ i ≤ num_msg_types⌝
    )]> 
      ∅)
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "fds_init" ["#0", "#4", "#1"] [
      (all_goals simp only [initialized_fifos, byte_table_size_eq, num_priorities, num_msg_types, byte_count_eq] at *),
      (all_goals first | omega | exact initial_callbacks_at _ _ | (solve | simp only [initial_callbacks_at]; decide) | (simp only [initial_queues, initial_callbacks, List.map_replicate]; first | apply uniform_prefix_step <;> omega | apply uniform_prefix_done; omega)),
    ]
end proof_fds_init
end RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_fds_init
