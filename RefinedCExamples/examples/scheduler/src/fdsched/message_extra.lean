import RefinedCExamples.examples.scheduler.src.fdsched.basic_definitions

/-! RefinedC 2e89846b, scheduler/message_extra.v. The classifier is the
only component of the scheduler model needed to update a message. -/
namespace RefinedCExamples.examples.scheduler.src.fdsched.message_extra
open RefinedCExamples.examples.scheduler.src.fdsched.scheduler_interface

structure message_data where
  m_type : Nat
  m_length : Int
  m_id : PacketID
  deriving Inhabited

def set_msg_type (msg : message_data) (tag : Nat) : message_data :=
  { msg with m_type := tag }

def update_msg_type (classify : PacketID → Nat) (msg : message_data) : message_data :=
  set_msg_type msg (classify msg.m_id)

open RefinedC.Iris RefinedC.Lithium Iris Iris.BI

@[li_instance] instance (priority := 1001 - 0) simpl_exist_message_data {GF : BundledGFunctors} :
    SimplExist (GF := GF) message_data (fun P => iprop(∃ tag len id, P ⟨tag, len, id⟩)) where
  simpl_exist P := by
    iintro ⟨%tag, %len, %id, H⟩
    iexists ⟨tag, len, id⟩
    iexact H

end RefinedCExamples.examples.scheduler.src.fdsched.message_extra
