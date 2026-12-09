/* shift right.
 * Contract: Returns exactly 3.
 * Reference: pinned RefinedC theories/typing/bitfield.v.
 */
[[rc::returns("{3} @ int<u32>")]]
unsigned int shift_right(void) { return 12U >> 2; }
