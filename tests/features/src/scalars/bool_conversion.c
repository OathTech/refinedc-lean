/* Conversion of an integer to _Bool.
 * Contract: Returns exactly 1; conversion to _Bool tests against zero and does not truncate.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("{1} @ int<i32>")]]
int bool_conversion(void) { _Bool b = 256; return b; }
