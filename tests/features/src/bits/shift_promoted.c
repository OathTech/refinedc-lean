/* Left shift of a promoted unsigned char.
 * Contract: Returns exactly 256; the operand is promoted to int before the shift.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("{256} @ int<i32>")]]
int shift_promoted(void) { unsigned char a = 1; return a << 8; }
