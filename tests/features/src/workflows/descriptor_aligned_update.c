/* Descriptor-backed symbolic bitfield update.
 * Uses a field-aligned keep mask and constructor-order OR operands.
 * Contract: Replaces the low byte in owned memory and preserves the high byte through BitfieldDesc.
 * Reference: pinned RefinedC linux/casestudies/pgtable.c.
 */
//@rc::import bytes_aligned_model from feature_suite.src.workflows.descriptor_aligned_update
#ifdef REFINEDC_LEAN
//@rc::import GroundBounds from RefinedC.LeanSupport (for proofs only)
[[rc::parameters("p : loc", "lo : Int", "hi : Int", "v : Int")]]
[[rc::args("p @ &own<{Bytes.mk lo hi} @ bitfield<Bytes>>", "{bf_mask_cons 8 8 bf_nil} @ bitfield_raw<u32>", "{bf_cons 0 8 v bf_nil} @ bitfield_raw<u32>")]]
[[rc::ensures("own p : {Bytes.mk v hi} @ bitfield<Bytes>")]]
#else
[[rc::parameters("p : loc", "lo : Z", "hi : Z", "v : Z")]]
[[rc::args("p @ &own<{mk_bytes lo hi} @ bitfield<Bytes>>", "{bf_mask_cons 8 8 bf_nil} @ bitfield_raw<u32>", "{bf_cons 0 8 v bf_nil} @ bitfield_raw<u32>")]]
[[rc::ensures("own p : {mk_bytes v hi} @ bitfield<Bytes>")]]
#endif
[[rc::requires("{0 ≤ lo ∧ lo < 256}", "{0 ≤ hi ∧ hi < 256}", "{0 ≤ v ∧ v < 256}")]]
void descriptor_aligned_update(unsigned int *p, unsigned int keep, unsigned int replacement) {
 *p=replacement | (*p & keep);
}
