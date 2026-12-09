/* or.
 * Contract: Returns exactly 14.
 * Reference: pinned RefinedC theories/typing/bitfield.v.
 */
[[rc::returns("{14} @ int<u32>")]]
unsigned int or(void) { return 10U | 6U; }
