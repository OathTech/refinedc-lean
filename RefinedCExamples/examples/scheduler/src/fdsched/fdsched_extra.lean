import RefinedCExamples.examples.scheduler.src.fdsched.scheduler_extra

/-! RefinedC 2e89846b, scheduler/fdsched_extra.v. The generated specification
imports this module after priority_extra, so its array_p uses a total capacity. -/
namespace RefinedCExamples.examples.scheduler.src.fdsched.fdsched_extra
open RefinedC.Caesium RefinedC.Iris RefinedC.Typing Iris
open RefinedCExamples.examples.scheduler.src.fdsched
open scheduler_interface basic_definitions message_extra priority_extra scheduler_extra

abbrev array_p {GF : BundledGFunctors} [TypeG GF] (ly : layout) (elts : List (RefinedType GF)) (n : Nat) :=
  array ly (elts ++ List.replicate (n - elts.length) (uninit ly))

structure fd_sched where
  input_channels : List Int
  sched_state : npfp_sched

def fds_set_callback_func (s : fd_sched) (tag priority : Nat) : fd_sched :=
  ⟨s.input_channels, ⟨s.sched_state.callbacks.set tag priority, s.sched_state.msg_qs,
    by simpa using s.sched_state.callbacks_bounded, s.sched_state.msg_qs_bounded⟩⟩

def fds_add_channel_func (s : fd_sched) (fd : Int) : fd_sched :=
  { s with input_channels := s.input_channels ++ [fd] }

def generate_msg_corresponding_to_packetID (arrivals : PacketArrivals) (id : PacketID) : message_data :=
  ⟨0, (get_packet_data arrivals id).length, id⟩

def add_pending_msg_to_scheduler (classify : PacketID → Nat) (arrivals : PacketArrivals)
    (t : Nat) (fd : Int) (s : npfp_sched) : npfp_sched :=
  if (arrivals.packetArrivals fd t).isSome then
    npfp_enqueue_func classify s (generate_msg_corresponding_to_packetID arrivals ⟨fd, t⟩)
  else s

def receive_one_message_func (classify : PacketID → Nat) (arrivals : PacketArrivals)
    (t : Nat) (fd : Int) (s : fd_sched) : fd_sched :=
  { s with sched_state := add_pending_msg_to_scheduler classify arrivals t fd s.sched_state }

theorem packet_data_len (arrivals : PacketArrivals) (id : PacketID) :
    ((get_packet_data arrivals id).length : Int) ≤ max_int i32 := by
  have h : (get_packet_data arrivals id).length ≤ max_msg_len.toNat := by
    unfold get_packet_data
    exact List.length_take_le _ _
  exact Int.le_trans (Int.ofNat_le.mpr h) (by unfold max_msg_len; decide)

theorem receive_one_message_no_pending (classify : PacketID → Nat) (arrivals : PacketArrivals)
    (t : Nat) (fd : Int) (s : fd_sched) (h : arrivals.packetArrivals fd t = none) :
    receive_one_message_func classify arrivals t fd s = s := by
  simp [receive_one_message_func, add_pending_msg_to_scheduler, h]

theorem get_packet_data_no_pending (arrivals : PacketArrivals) (id : PacketID)
    (h : arrivals.packetArrivals id.fd id.readIndex = none) :
    get_packet_data arrivals id = [] := by simp [get_packet_data, h]

def receive_n_messages_func (classify : PacketID → Nat) (arrivals : PacketArrivals)
    (t : Nat) (fd : Int) (s : fd_sched) : Nat → fd_sched
  | 0 => s
  | n + 1 => receive_one_message_func classify arrivals (t + n) fd (receive_n_messages_func classify arrivals t fd s n)

def fd_has_at_least_n_msgs (a : PacketArrivals) (fd : Int) (m t : Nat) :=
  ∀ i, i < m → (a.packetArrivals fd (t + i)).isSome = true

def fd_has_n_msgs (a : PacketArrivals) (fd : Int) (m t : Nat) :=
  fd_has_at_least_n_msgs a fd m t ∧ (a.packetArrivals fd (t + m)).isSome = false

def check_n_channels_func' (classify : PacketID → Nat) (a : PacketArrivals) (t : Nat) (s : fd_sched) :
    List Int → List Nat → fd_sched
  | fd :: fds, n :: ns =>
    check_n_channels_func' classify a (t + n + 1) (receive_n_messages_func classify a t fd s n) fds ns
  | _, _ => s

def check_n_channels_func (classify : PacketID → Nat) (a : PacketArrivals)
    (t : Nat) (s : fd_sched) (n : Nat) (ns : List Nat) :=
  check_n_channels_func' classify a t s (s.input_channels.take n) ns

-- Keep the state returned by a channel pass intact while inferring a
-- callee's state parameter. Its channel projection is proved in fdsched_proof.
attribute [irreducible] check_n_channels_func

/-- Equality from the channel-loop invariant. Keeping it folded during C
typing lets the call use the current scheduler as its state argument. -/
@[irreducible] def checked_prefix (c : PacketID → Nat) (a : PacketArrivals) (t : Nat)
    (s : fd_sched) (i : Nat) (ns : List Nat) (current : fd_sched) : Prop :=
  current = check_n_channels_func c a t s i ns

def fds_have_n_msgs (a : PacketArrivals) : List Int → List Nat → Nat → Prop
  | [], [], _ => True
  | fd :: fds, n :: ns, t => fd_has_n_msgs a fd n t ∧ fds_have_n_msgs a fds ns (t + n + 1)
  | _, _, _ => False

def num_reads_for_ns (ns : List Nat) := ns.length + ns.sum

-- Global Opaque in fdsched_extra.v before the round-list model.
attribute [irreducible] num_reads_for_ns

def check_channels_until_empty_func (classify : PacketID → Nat) (a : PacketArrivals)
    (t : Nat) (s : fd_sched) : List (List Nat) → fd_sched
  | [] => s
  | ns :: rest => check_channels_until_empty_func classify a (t + num_reads_for_ns ns)
      (check_n_channels_func classify a t s s.input_channels.length ns) rest

def num_reads_for_ns_list (rounds : List (List Nat)) := (rounds.map num_reads_for_ns).sum

def fds_have_ns_list_msgs (a : PacketArrivals) (fds : List Int) : List (List Nat) → Nat → Prop
  | [], _ => True
  | ns :: rest, t => (∃ n ∈ ns, n ≠ 0) ∧ fds_have_n_msgs a fds ns t ∧
      fds_have_ns_list_msgs a fds rest (t + num_reads_for_ns ns)

def fds_have_ns_list_msgs_done (a : PacketArrivals) (fds : List Int) (rounds : List (List Nat)) (t : Nat) :=
  let initial := rounds.take (rounds.length - 1)
  fds_have_ns_list_msgs a fds initial t ∧
    match rounds.getLast? with
    | none => False
    | some ns => fds_have_n_msgs a fds ns (t + num_reads_for_ns_list initial) ∧ ∀ n ∈ ns, n = 0

open RefinedC.Lithium Iris.BI
variable {GF : BundledGFunctors}

def FindErrNo (m : SchedulerModel GF) : FindInContextInfo GF := ⟨Int, m.isErrno⟩

theorem find_in_context_err_no (m : SchedulerModel GF) (T : Int → IProp GF) :
    iprop(∃ n, m.isErrno n ∗ T n) ⊢ find_in_context (FindErrNo m) T := .rfl

@[reducible] def find_in_context_err_no_inst := [instance find_in_context_err_no with FICSyntactic]
attribute [instance 1001 - 1, li_instance] find_in_context_err_no_inst

@[li_instance] instance (priority := 1001 - 0) related_to_err_no {A : Type} (m : SchedulerModel GF) (n : A → Int) :
    RelatedTo (fun x => m.isErrno (n x)) := ⟨FindErrNo m⟩

theorem subsume_is_errno {A : Type} (m : SchedulerModel GF) (M : LiModal GF)
    (n : Int) (ns : A → Int) (G : A → IProp GF) :
    subsume (m.isErrno n) M (fun x => m.isErrno (ns x)) G :-
      ∃ x, exhale ⌜n = ns x⌝; return G x := by
  change iprop(∃ x, ⌜n = ns x⌝ ∗ G x) ⊢ _
  unfold subsume
  iintro ⟨%x, %heq, HG⟩ H
  iapply M.li_modal_intro
  iexists x
  rw [heq]
  iframe

@[reducible] def subsume_is_errno_inst := [instance subsume_is_errno]
attribute [instance 1001, li_instance] subsume_is_errno_inst

end RefinedCExamples.examples.scheduler.src.fdsched.fdsched_extra
