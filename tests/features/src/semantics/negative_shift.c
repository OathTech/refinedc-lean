/* Implementation-defined right shift of negative signed integer.
 * Contract: Returns exactly -2.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
[[rc::returns("{-2} @ int<i32>")]]
int negative_shift(void) { return -4 >> 1; }
