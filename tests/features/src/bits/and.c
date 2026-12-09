/* and.
 * Contract: Returns exactly 2.
 * Reference: pinned RefinedC theories/typing/bitfield.v.
 */
[[rc::returns("{2} @ int<u32>")]]
unsigned int and(void) { return 10U & 6U; }
