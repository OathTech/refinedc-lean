/* mask.
 * Contract: Returns exactly 28.
 * Reference: pinned RefinedC theories/typing/bitfield.v.
 */
[[rc::returns("{28} @ int<u32>")]]
unsigned int mask(void) { return ((1U << 5) - 1U) ^ ((1U << 2) - 1U); }
