/* signed maximum.
 * Contract: Returns exactly 2147483647.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
[[rc::returns("{2147483647} @ int<i32>")]]
int signed_maximum(void) { return 2147483647; }
