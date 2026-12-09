/* remainder both negative.
 * Contract: Returns exactly -1.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
[[rc::returns("{-1} @ int<i32>")]]
int remainder_both_negative(void) { return -7%-3; }
