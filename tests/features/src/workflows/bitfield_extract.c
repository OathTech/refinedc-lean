/* Symbolic raw bitfield operation.
 * Contract: Symbolic byte fields: extracts the low byte.
 * Reference: pinned RefinedC linux/casestudies/pgtable.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("lo : Int", "hi : Int")]]
#else
[[rc::parameters("lo : Z", "hi : Z")]]
#endif
[[rc::args("{bf_cons 0 8 lo (bf_cons 8 8 hi bf_nil)} @ bitfield_raw<u32>")]]
[[rc::requires("{0 ≤ lo ∧ lo < 256}", "{0 ≤ hi ∧ hi < 256}")]]
[[rc::returns("{lo} @ int<u32>")]]
unsigned int bitfield_extract(unsigned int x) { return x & 255U; }
