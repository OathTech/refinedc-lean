/* signed minimum.
 * Contract: Returns exactly -2147483648.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
[[rc::returns("{-2147483648} @ int<i32>")]]
int signed_minimum(void) { return (-2147483647 - 1); }
