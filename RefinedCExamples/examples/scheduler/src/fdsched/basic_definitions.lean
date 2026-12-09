import RefinedCExamples.examples.scheduler.src.fdsched.scheduler_interface

/-! RefinedC 2e89846b, scheduler/basic_definitions.v. -/
namespace RefinedCExamples.examples.scheduler.src.fdsched.basic_definitions
open RefinedC.Caesium
open RefinedCExamples.examples.scheduler.src.fdsched.scheduler_interface

structure PacketArrivals where
  packetArrivals : Int → Nat → Option (List Int)

def max_msg_len : Int := 4096 - (ly_size u8 : Int) - (ly_size size_t : Int) - (ly_size void_ptr : Int)

def get_packet_data (arrivals : PacketArrivals) (id : PacketID) : List Int :=
  ((arrivals.packetArrivals id.fd id.readIndex).getD []).take max_msg_len.toNat

-- Global Opaque in upstream; the equations remain available to side proofs.
attribute [irreducible] get_packet_data max_msg_len

/-- The value returned by the upstream read contract. Keep its existential
packet separate from the (fd, t) argument used to query availability. -/
def read_result (a : PacketArrivals) (fd : Int) (t : Nat) (p : PacketID) : Int :=
  if (a.packetArrivals fd t).isSome then ((get_packet_data a p).length : Int) else -1

-- Keep the conditional folded during typing; the proof module supplies its branch laws.
attribute [irreducible] read_result

/-- The single-receive return convention used by the descriptor loop. -/
def receive_status (present : Bool) : Int := if present then 0 else -1

simpl_never receive_status
hint_opaque receive_status : typeclass_instances

def EWOULDBLOCK : Nat := 80

open RefinedC.Iris RefinedC.Lithium Iris Iris.BI
variable {GF : BundledGFunctors}

@[li_instance] instance (priority := 1001 - 0) curr_read_index_related_to {A : Type} (m : SchedulerModel GF) (t : A → Nat) :
    RelatedTo (fun x => m.currReadIndex (t x)) := ⟨FindDirect m.currReadIndex⟩

theorem subsume_curr_read_index {A : Type} (m : SchedulerModel GF) (M : LiModal GF)
    (t : Nat) (ts : A → Nat) (G : A → IProp GF) :
    iprop(∃ x, ⌜t = ts x⌝ ∗ G x) ⊢ subsume (m.currReadIndex t) M (fun x => m.currReadIndex (ts x)) G := by
  unfold subsume
  iintro ⟨%x, %heq, HG⟩ H
  iapply M.li_modal_intro
  iexists x
  rw [heq]
  iframe

@[reducible] def subsume_curr_read_index_inst := [instance subsume_curr_read_index]
attribute [instance 1001, li_instance] subsume_curr_read_index_inst

end RefinedCExamples.examples.scheduler.src.fdsched.basic_definitions
