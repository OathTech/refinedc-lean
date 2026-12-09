/* complement.
 * Contract: Returns exactly 4294967295.
 * Reference: pinned RefinedC theories/typing/bitfield.v.
 */
[[rc::returns("{4294967295} @ int<u32>")]]
unsigned int complement(void) { return ~0U; }
