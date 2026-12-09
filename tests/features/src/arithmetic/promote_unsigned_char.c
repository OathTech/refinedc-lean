/* Integer promotion of unsigned char operands.
 * Contract: Returns exactly 300; the sum is computed at int, not at unsigned char.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("{300} @ int<i32>")]]
int promote_unsigned_char(void) { unsigned char a = 200; unsigned char b = 100; return a + b; }
