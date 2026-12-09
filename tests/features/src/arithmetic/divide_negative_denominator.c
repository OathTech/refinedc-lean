/* divide negative denominator.
 * Contract: Returns exactly -2.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
[[rc::returns("{-2} @ int<i32>")]]
int divide_negative_denominator(void) { return 7/-3; }
