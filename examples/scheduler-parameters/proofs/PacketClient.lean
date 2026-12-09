import proofs.src.packet.generated_proof_call_packet_tag
import proofs.src.packet.generated_proof_narrow_tag
import proofs.src.packet.generated_proof_packet_tag

namespace PacketClient
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI
open proofs.src.packet.packet_model proofs.src.packet.generated_code proofs.src.packet.generated_spec
open proofs.src.packet.generated_proof_call_packet_tag

private def three : PacketModel := ⟨fun _ => 3, ⟨fun _ => by decide⟩⟩
private def seven : PacketModel := ⟨fun _ => 7, ⟨fun _ => by decide⟩⟩

variable {GF : BundledGFunctors} [TypeG GF]

-- Read the return refinement and the remaining ownership directly from the generated contract.
private def packet : PacketID := ⟨4, 1⟩

example (model : PacketModel) :
    type_of_packet_tag (GF := GF) model = type_of_call_packet_tag model := rfl

example (p : loc) (tail : List PacketID) :
    ((type_of_call_packet_tag (GF := GF) three (p, packet, tail)).fp_fr ()).fr_rty =
      (3 : Int) @@ int u8 := rfl

example (p : loc) (tail : List PacketID) :
    ((type_of_call_packet_tag (GF := GF) seven (p, packet, tail)).fp_fr ()).fr_rty =
      (7 : Int) @@ int u8 := rfl

example (model : PacketModel) (p : loc) (id : PacketID) (tail : List PacketID) :
    ((type_of_call_packet_tag (GF := GF) model (p, id, tail)).fp_fr ()).fr_R =
      (p ◁ₗ ((id :: tail) @@ packet_list model)) := rfl

example (model : PacketModel) :
    ⊢ typed_function (GF := GF) impl_packet_tag (type_of_packet_tag model) :=
  proofs.src.packet.generated_proof_packet_tag.type_packet_tag model

example (classify : PacketID → Nat) (bound : ∀ id, (classify id : Int) < max_int u8 + 1) :
    ⊢ typed_function (GF := GF) impl_narrow_tag (type_of_narrow_tag classify ⟨bound⟩) :=
  proofs.src.packet.generated_proof_narrow_tag.type_narrow_tag classify ⟨bound⟩

private abbrev Call (callee caller : PacketModel) (f : loc) : Prop :=
  ⊢ f ◁ᵥ f @@ function_ptr (type_of_packet_tag callee) -∗
    typed_function (GF := GF) (impl_call_packet_tag f) (type_of_call_packet_tag caller)

private def threeAlias : PacketModel := three

section
-- Compare the contracts passed to the public pointer type. Unfolding its Iris
-- implementation during a mismatched application exhausts the default budget.
attribute [local irreducible] function_ptr

theorem call_three (f : loc) : Call (GF := GF) three three f := by
  have body := type_call_packet_tag (GF := GF) f three
  fail_if_success
    have : Call (GF := GF) seven three f := body
  exact (show Call (GF := GF) threeAlias three f from body)

end

theorem call_seven (f : loc) : Call (GF := GF) seven seven f :=
  type_call_packet_tag f seven

theorem rejects_256 (id : PacketID) : ¬ ∃ model : PacketModel, model.identifyType id = 256 := by
  rintro ⟨model, h⟩
  have bound := model.bounded.lt_succ id
  rw [h] at bound
  exact (by decide : ¬ ((256 : Int) < max_int u8 + 1)) bound

end PacketClient
