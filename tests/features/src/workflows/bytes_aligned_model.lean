import RefinedC
namespace feature_suite.src.workflows.descriptor_aligned_update.bytes_aligned_model
open RefinedC.Caesium RefinedC.Lithium RefinedC.Typing
structure Bytes where
  low : Int
  high : Int
def bytes_repr (b : Bytes) : Int := bf_cons 0 8 b.low (bf_cons 8 8 b.high bf_nil)
simpl_arguments bytes_repr _ /
def bytes_wf (b : Bytes) : Prop := 0 ≤ b.low ∧ b.low < 256 ∧ 0 ≤ b.high ∧ b.high < 256
hint_opaque bytes_wf : typeclass_instances
@[li_instance] instance simplify_bytes_wf (b : Bytes) :
    SimplImpl (bytes_wf b) (0 ≤ b.low ∧ b.low < 256 ∧ 0 ≤ b.high ∧ b.high < 256) := ⟨Iff.rfl⟩
@[li_instance] instance : BitfieldDesc Bytes where
  bitfield_it := u32
  bitfield_repr := bytes_repr
  bitfield_wf := bytes_wf
end feature_suite.src.workflows.descriptor_aligned_update.bytes_aligned_model
