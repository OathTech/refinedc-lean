/* remainder negative denominator.
 * Contract: Returns exactly 1.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
[[rc::returns("{1} @ int<i32>")]]
int remainder_negative_denominator(void) { return 7%-3; }
