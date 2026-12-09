/* xor.
 * Contract: Returns exactly 12.
 * Reference: pinned RefinedC theories/typing/bitfield.v.
 */
[[rc::returns("{12} @ int<u32>")]]
unsigned int xor(void) { return 10U ^ 6U; }
