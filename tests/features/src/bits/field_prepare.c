/* field prepare.
 * Contract: Returns exactly 12.
 * Reference: pinned RefinedC theories/typing/bitfield.v.
 */
[[rc::returns("{12} @ int<u32>")]]
unsigned int field_prepare(void) { return (3U << 2) & 28U; }
