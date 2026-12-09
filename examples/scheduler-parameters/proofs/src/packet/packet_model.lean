import RefinedC.Typing

namespace proofs.src.packet.packet_model
open RefinedC.Caesium

structure PacketID where
  fd : Int
  readIndex : Nat
  deriving Inhabited

/-- The scheduler's classifier law, supplied explicitly by the client. -/
structure ByteBound (classify : PacketID → Nat) : Prop where
  lt_succ (id : PacketID) : (classify id : Int) < max_int u8 + 1

theorem ByteBound.tag_le {classify : PacketID → Nat} (bound : ByteBound classify) (id : PacketID) :
    (classify id : Int) ≤ max_int u8 :=
  Int.le_of_lt_add_one (bound.lt_succ id)

structure PacketModel where
  identifyType : PacketID → Nat
  bounded : ByteBound identifyType

end proofs.src.packet.packet_model
