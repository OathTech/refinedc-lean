/* Configured plain-char signedness.
 * Contract: Returns exactly -1.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
[[rc::returns("{-1} @ int<i32>")]]
int plain_char(void) { return (char)255; }
