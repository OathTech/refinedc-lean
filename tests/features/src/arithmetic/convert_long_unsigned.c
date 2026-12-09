/* Usual arithmetic conversions between long and unsigned int.
 * Contract: Returns exactly 1; the unsigned operand converts to long, so -1 < 1 holds.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("{1} @ int<i32>")]]
int convert_long_unsigned(void) { long a = -1; unsigned int b = 1; return a < b; }
