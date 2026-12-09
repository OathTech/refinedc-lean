import RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_receive_one_message

/-! Concrete clients of the scheduler's generated interface. An empty packet
is still a successful read. Its zero bytes alone cannot distinguish it from
the empty buffer left by an absent packet. -/
namespace RefinedCExamples.SchedulerClient
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI
open RefinedCExamples.examples.scheduler.src.fdsched
open scheduler_interface basic_definitions message_extra fdsched_extra generated_code generated_spec

private def absent : PacketArrivals := ⟨fun _ _ => none⟩
private def emptyPacket : PacketArrivals := ⟨fun _ _ => some []⟩

variable {GF : BundledGFunctors} [TypeG GF] [MallocG GF]

-- Both examples admit an incremented read index and upstream's errno 80.
private def three (GF : BundledGFunctors) : SchedulerModel GF where
  identifyType _ := 3
  bounded := ⟨fun _ => by decide⟩
  currReadIndex t := iprop(⌜3 ≤ t⌝)
  isErrno n := iprop(⌜n = 80⌝)

private def seven (GF : BundledGFunctors) : SchedulerModel GF where
  identifyType _ := 7
  bounded := ⟨fun _ => by decide⟩
  currReadIndex t := iprop(⌜7 ≤ t⌝)
  isErrno n := iprop(⌜n = 80 ∨ n = 11⌝)

example (msg : message_data) (l : loc) :
    ((type_of_message_identify_type (three GF) absent (msg, l)).fp_fr ()).fr_rty =
      (3 : Int) @@ int u8 := rfl

example (msg : message_data) (l : loc) :
    ((type_of_message_identify_type (seven GF) emptyPacket (msg, l)).fp_fr ()).fr_rty =
      (7 : Int) @@ int u8 := rfl

example (fd err : Int) (l : loc) (t : Nat) :
    (type_of_read (three GF) absent ([], fd, l, t, err)).fp_Pa =
      iprop(⌜3 ≤ t⌝ ∗ ⌜err = 80⌝) := rfl

example (fd err : Int) (l : loc) (t : Nat) :
    (type_of_read (seven GF) emptyPacket ([], fd, l, t, err)).fp_Pa =
      iprop(⌜7 ≤ t⌝ ∗ ⌜err = 80 ∨ err = 11⌝) := rfl

example (m : SchedulerModel GF) (s : fd_sched) (p : loc) (fd err : Int) (t : Nat) :
    ((type_of_receive_one_message m absent (s, p, fd, t, err)).fp_fr (80 : Int)).fr_rty =
      (-1 : Int) @@ int i32 := rfl

example (m : SchedulerModel GF) (s : fd_sched) (p : loc) (fd err : Int) (t : Nat) :
    ((type_of_receive_one_message m emptyPacket (s, p, fd, t, err)).fp_fr err).fr_rty =
      (0 : Int) @@ int i32 := rfl

example (m : SchedulerModel GF) (s : fd_sched) (fd : Int) (t : Nat) :
    receive_one_message_func m.identifyType absent t fd s = s :=
  receive_one_message_no_pending _ _ _ _ _ rfl

example (m : SchedulerModel GF) (s : fd_sched) (fd : Int) (t : Nat) :
    (receive_one_message_func m.identifyType emptyPacket t fd s).sched_state =
      scheduler_extra.npfp_enqueue_func m.identifyType s.sched_state
        (generate_msg_corresponding_to_packetID emptyPacket ⟨fd, t⟩) := rfl

-- The same arrival schedule occurs in the read and enqueue premises and in
-- the caller postcondition. Each specialization applies the generated body.
private abbrev Receive (m : SchedulerModel GF) (a : PacketArrivals)
    (free enqueue read xmalloc : loc) : Prop :=
  ⊢ free ◁ᵥ free @@ function_ptr type_of_free -∗
    enqueue ◁ᵥ enqueue @@ function_ptr (type_of_npfp_enqueue m a) -∗
    read ◁ᵥ read @@ function_ptr (type_of_read m a) -∗
    xmalloc ◁ᵥ xmalloc @@ function_ptr type_of_xmalloc -∗
    typed_function (GF := GF) (impl_receive_one_message free enqueue read xmalloc)
      (type_of_receive_one_message m a)

theorem receive_absent (free enqueue read xmalloc : loc) :
    Receive (three GF) absent free enqueue read xmalloc :=
  generated_proof_receive_one_message.type_receive_one_message free enqueue read xmalloc (three GF) absent

theorem receive_empty (free enqueue read xmalloc : loc) :
    Receive (seven GF) emptyPacket free enqueue read xmalloc :=
  generated_proof_receive_one_message.type_receive_one_message free enqueue read xmalloc (seven GF) emptyPacket

end RefinedCExamples.SchedulerClient
