import RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_check_channels
import RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_check_channels_until_empty
import RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_fds_init
import RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_highest_pending_priority
import RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_message_queue_add
import RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_message_queue_empty
import RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_message_queue_remove
import RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_nop_callback
import RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_npfp_dequeue
import RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_npfp_enqueue
import RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_prio_level_init
import RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_priority_level_clear
import RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_priority_level_set
import RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_priority_search_none_found
import RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_receive_messages
import RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_receive_one_message
import RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_safe_exit
import RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_xmalloc

/-! Internal scheduler calls use the generated bodies installed at their C
symbol addresses. The remaining function-pointer premises are the external
contracts of the corresponding call chain. -/
namespace RefinedCExamples.SchedulerLink
open RefinedC.Caesium RefinedC.Iris RefinedC.Typing Iris Iris.BI Iris.ProofMode
open RefinedC.Typing.BuiltinsSpecs (type_of___builtin_ffsll)
open RefinedCExamples.examples.scheduler.src.fdsched
open scheduler_interface basic_definitions generated_code generated_spec
open generated_proof_check_channels generated_proof_check_channels_until_empty generated_proof_fds_init
open generated_proof_nop_callback generated_proof_prio_level_init
open generated_proof_highest_pending_priority generated_proof_message_queue_add
open generated_proof_message_queue_empty generated_proof_message_queue_remove
open generated_proof_npfp_dequeue generated_proof_npfp_enqueue
open generated_proof_priority_level_clear generated_proof_priority_level_set
open generated_proof_priority_search_none_found generated_proof_receive_messages
open generated_proof_receive_one_message generated_proof_safe_exit
open generated_proof_xmalloc

variable {GF : BundledGFunctors} [TypeG GF]

private theorem pointer_of_body {A : Type} {l : loc} {fn : function} {fp : A → FnParams GF} :
    fntbl_entry l fn -∗ typed_function fn fp -∗ l ◁ᵥ l @@ function_ptr fp := by
  iintro Hentry Hbody
  dsimp only [with_refinement_mk, function_ptr, function_ptr_type]
  iexists fn
  iframe Hentry
  isplit; exact pure_intro rfl
  inext; iexact Hbody

variable [MallocG GF]

theorem npfp_dequeue_linked (g : String → loc) (arrivals : PacketArrivals) :
    ⊢ fntbl_entry (g "highest_pending_priority") (impl_highest_pending_priority (g "__builtin_ffsll")) -∗
    fntbl_entry (g "message_queue_empty") impl_message_queue_empty -∗
    fntbl_entry (g "message_queue_remove") (impl_message_queue_remove (g "message_queue_empty")) -∗
    fntbl_entry (g "priority_level_clear") impl_priority_level_clear -∗
    fntbl_entry (g "priority_search_none_found") impl_priority_search_none_found -∗
    g "__builtin_ffsll" ◁ᵥ (g "__builtin_ffsll") @@ function_ptr type_of___builtin_ffsll -∗
    typed_function (GF := GF) (impl_npfp_dequeue (g "highest_pending_priority")
      (g "message_queue_empty") (g "message_queue_remove") (g "priority_level_clear")
      (g "priority_search_none_found")) (type_of_npfp_dequeue arrivals) := by
  iintro #EFind #EEmpty #ERemove #EClear #ENone #HFfs
  ihave #HFind := pointer_of_body (fp := type_of_highest_pending_priority) $$ EFind [ ]
  · iapply type_highest_pending_priority _ $$ HFfs
  ihave #HEmpty := pointer_of_body (fp := type_of_message_queue_empty arrivals) $$ EEmpty [ ]
  · iapply type_message_queue_empty arrivals
  ihave #HRemove := pointer_of_body (fp := type_of_message_queue_remove arrivals) $$ ERemove [ ]
  · iapply type_message_queue_remove _ arrivals $$ HEmpty
  ihave #HClear := pointer_of_body (fp := type_of_priority_level_clear) $$ EClear [ ]
  · iapply type_priority_level_clear
  ihave #HNone := pointer_of_body (fp := type_of_priority_search_none_found) $$ ENone [ ]
  · iapply type_priority_search_none_found
  iapply type_npfp_dequeue _ _ _ _ _ arrivals $$ HFind HEmpty HRemove HClear HNone

theorem receive_messages_linked (g : String → loc) (model : SchedulerModel GF) (arrivals : PacketArrivals) :
    ⊢ fntbl_entry (g "message_queue_add") impl_message_queue_add -∗
    fntbl_entry (g "priority_level_set") impl_priority_level_set -∗
    fntbl_entry (g "npfp_enqueue")
      (impl_npfp_enqueue (g "message_identify_type") (g "message_queue_add") (g "priority_level_set")) -∗
    fntbl_entry (g "safe_exit") impl_safe_exit -∗
    fntbl_entry (g "xmalloc") (impl_xmalloc (g "malloc") (g "safe_exit")) -∗
    fntbl_entry (g "receive_one_message")
      (impl_receive_one_message (g "free") (g "npfp_enqueue") (g "read") (g "xmalloc")) -∗
    g "__builtin_errno" ◁ᵥ (g "__builtin_errno") @@ function_ptr (type_of___builtin_errno model) -∗
    g "free" ◁ᵥ (g "free") @@ function_ptr type_of_free -∗
    g "message_identify_type" ◁ᵥ (g "message_identify_type") @@
      function_ptr (type_of_message_identify_type model arrivals) -∗
    g "read" ◁ᵥ (g "read") @@ function_ptr (type_of_read model arrivals) -∗
    g "malloc" ◁ᵥ (g "malloc") @@ function_ptr type_of_malloc -∗
    typed_function (GF := GF) (impl_receive_messages (g "__builtin_errno") (g "receive_one_message"))
      (type_of_receive_messages model arrivals) := by
  iintro #EAdd #ESet #EEnqueue #EExit #EXmalloc #EReceive #HErrno #Hfree #HClassify #Hread #Hmalloc
  ihave #HAdd := pointer_of_body (fp := type_of_message_queue_add arrivals) $$ EAdd [ ]
  · iapply type_message_queue_add arrivals
  ihave #HSet := pointer_of_body (fp := type_of_priority_level_set) $$ ESet [ ]
  · iapply type_priority_level_set
  ihave #HEnqueue := pointer_of_body (fp := type_of_npfp_enqueue model arrivals) $$ EEnqueue [ ]
  · iapply type_npfp_enqueue _ _ _ model arrivals $$ HClassify HAdd HSet
  ihave #HExit := pointer_of_body (fp := type_of_safe_exit) $$ EExit [ ]
  · iapply type_safe_exit
  ihave #HXmalloc := pointer_of_body (fp := type_of_xmalloc) $$ EXmalloc [ ]
  · iapply type_xmalloc _ _ $$ Hmalloc HExit
  ihave #HReceive := pointer_of_body (fp := type_of_receive_one_message model arrivals) $$ EReceive [ ]
  · iapply type_receive_one_message _ _ _ _ model arrivals $$ Hfree HEnqueue Hread HXmalloc
  iapply type_receive_messages _ _ model arrivals $$ HErrno HReceive

/-- The initialization routine obtains both internal function pointers from their installed C bodies. -/
theorem fds_init_linked (g : String → loc) (arrivals : PacketArrivals) :
    ⊢ fntbl_entry (g "nop_callback") impl_nop_callback -∗
    fntbl_entry (g "prio_level_init") impl_prio_level_init -∗
    typed_function (GF := GF) (impl_fds_init (g "nop_callback") (g "prio_level_init"))
      (type_of_fds_init arrivals) := by
  iintro #ENop #EPrio
  ihave #HNop := pointer_of_body (fp := type_of_nop_callback arrivals) $$ ENop [ ]
  · iapply type_nop_callback arrivals
  ihave #HPrio := pointer_of_body (fp := type_of_prio_level_init) $$ EPrio [ ]
  · iapply type_prio_level_init
  iapply type_fds_init _ _ arrivals $$ HNop HPrio

/-- Connect the outer polling loop to the scan and the full receive call chain. -/
theorem check_channels_until_empty_linked (g : String → loc) (model : SchedulerModel GF)
    (arrivals : PacketArrivals) :
    ⊢ fntbl_entry (g "check_channels") (impl_check_channels (g "receive_messages")) -∗
    fntbl_entry (g "receive_messages") (impl_receive_messages (g "__builtin_errno") (g "receive_one_message")) -∗
    fntbl_entry (g "message_queue_add") impl_message_queue_add -∗
    fntbl_entry (g "priority_level_set") impl_priority_level_set -∗
    fntbl_entry (g "npfp_enqueue")
      (impl_npfp_enqueue (g "message_identify_type") (g "message_queue_add") (g "priority_level_set")) -∗
    fntbl_entry (g "safe_exit") impl_safe_exit -∗
    fntbl_entry (g "xmalloc") (impl_xmalloc (g "malloc") (g "safe_exit")) -∗
    fntbl_entry (g "receive_one_message")
      (impl_receive_one_message (g "free") (g "npfp_enqueue") (g "read") (g "xmalloc")) -∗
    g "__builtin_errno" ◁ᵥ (g "__builtin_errno") @@ function_ptr (type_of___builtin_errno model) -∗
    g "free" ◁ᵥ (g "free") @@ function_ptr type_of_free -∗
    g "message_identify_type" ◁ᵥ (g "message_identify_type") @@
      function_ptr (type_of_message_identify_type model arrivals) -∗
    g "read" ◁ᵥ (g "read") @@ function_ptr (type_of_read model arrivals) -∗
    g "malloc" ◁ᵥ (g "malloc") @@ function_ptr type_of_malloc -∗
    typed_function (GF := GF) (impl_check_channels_until_empty (g "check_channels"))
      (type_of_check_channels_until_empty model arrivals) := by
  iintro #EScan #EDrain #EAdd #ESet #EEnqueue #EExit #EXmalloc #EReceive #HErrno #Hfree #HClassify #Hread #Hmalloc
  ihave #HDrain := pointer_of_body (fp := type_of_receive_messages model arrivals) $$ EDrain [ ]
  · iapply receive_messages_linked g model arrivals $$
      EAdd ESet EEnqueue EExit EXmalloc EReceive HErrno Hfree HClassify Hread Hmalloc
  ihave #HScan := pointer_of_body (fp := type_of_check_channels model arrivals) $$ EScan [ ]
  · iapply type_check_channels _ model arrivals $$ HDrain
  iapply type_check_channels_until_empty _ model arrivals $$ HScan

end RefinedCExamples.SchedulerLink
