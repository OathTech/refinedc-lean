/* Out-of-range signed conversion.
 * Contract: Returns exactly -1.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
[[rc::returns("{-1} @ int<i32>")]]
int signed_conversion(void) { return (signed char)255; }
