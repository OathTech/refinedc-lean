/* C unsigned wrap versus the range side condition of the default typing rule (Caesium itself wraps).
 * Contract: Returns exactly 0.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
[[rc::returns("{0} @ int<u32>")]]
unsigned int unsigned_wrap(void) { return 4294967295U + 1U; }
