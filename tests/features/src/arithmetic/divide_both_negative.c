/* divide both negative.
 * Contract: Returns exactly 2.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
[[rc::returns("{2} @ int<i32>")]]
int divide_both_negative(void) { return -7/-3; }
