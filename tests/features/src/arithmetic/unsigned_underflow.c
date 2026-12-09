/* unsigned underflow.
 * Contract: Returns exactly 4294967295.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
[[rc::returns("{4294967295} @ int<u32>")]]
unsigned int unsigned_underflow(void) { return 0U - 1U; }
