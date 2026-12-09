/* field extract.
 * Contract: Returns exactly 3.
 * Reference: pinned RefinedC theories/typing/bitfield.v.
 */
[[rc::returns("{3} @ int<u32>")]]
unsigned int field_extract(void) { return (44U & 28U) >> 2; }
