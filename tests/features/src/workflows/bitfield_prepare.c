/* Symbolic raw bitfield operation.
 * Contract: Symbolic byte fields: places the payload in bits 8..15.
 * Reference: pinned RefinedC linux/casestudies/pgtable.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("v : Int")]]
#else
[[rc::parameters("v : Z")]]
#endif
[[rc::args("v @ int<u32>")]]
[[rc::requires("{0 ≤ v ∧ v < 256}")]]
[[rc::returns("{bf_cons 8 8 v bf_nil} @ bitfield_raw<u32>")]]
unsigned int bitfield_prepare(unsigned int v) { return v << 8; }
