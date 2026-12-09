/* Symbolic raw bitfield operation.
 * Contract: Symbolic byte fields: replaces the low byte while preserving the high byte.
 * Reference: pinned RefinedC linux/casestudies/pgtable.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("lo : Int", "hi : Int", "v : Int")]]
#else
[[rc::parameters("lo : Z", "hi : Z", "v : Z")]]
#endif
[[rc::args("{bf_cons 0 8 lo (bf_cons 8 8 hi bf_nil)} @ bitfield_raw<u32>", "v @ int<u32>")]]
[[rc::requires("{0 ≤ lo ∧ lo < 256}", "{0 ≤ hi ∧ hi < 256}", "{0 ≤ v ∧ v < 256}")]]
[[rc::returns("{bf_cons 0 8 v (bf_cons 8 8 hi bf_nil)} @ bitfield_raw<u32>")]]
unsigned int bitfield_update(unsigned int x, unsigned int v) { return (x & ~255U) | v; }
