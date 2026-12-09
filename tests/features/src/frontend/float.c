/* float.
 * Contract: Returns 1 if this C form is translated faithfully.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("{1} @ int<i32>")]]
int float_case(void) { float n=1.5f; return n==1.5f; }
