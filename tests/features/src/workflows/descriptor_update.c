/* Descriptor-backed symbolic bitfield update.
 * Contract: Replaces the low byte in owned memory and preserves the high byte through BitfieldDesc.
 * Reference: pinned RefinedC linux/casestudies/pgtable.c.
 */
//@rc::import bytes_model from feature_suite.src.workflows.descriptor_update
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "lo : Int", "hi : Int", "v : Int")]]
[[rc::args("p @ &own<{Bytes.mk lo hi} @ bitfield<Bytes>>", "v @ int<u32>")]]
[[rc::ensures("own p : {Bytes.mk v hi} @ bitfield<Bytes>")]]
#else
[[rc::parameters("p : loc", "lo : Z", "hi : Z", "v : Z")]]
[[rc::args("p @ &own<{mk_bytes lo hi} @ bitfield<Bytes>>", "v @ int<u32>")]]
[[rc::ensures("own p : {mk_bytes v hi} @ bitfield<Bytes>")]]
#endif
[[rc::requires("{0 ≤ lo ∧ lo < 256}", "{0 ≤ hi ∧ hi < 256}", "{0 ≤ v ∧ v < 256}")]]
void descriptor_update(unsigned int *p, unsigned int v) { *p=(*p & ~255U) | v; }
