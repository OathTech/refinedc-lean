/* volatile.
 * Contract: Returns 7 if this C form is translated faithfully.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("{7} @ int<i32>")]]
int volatile_case(void) { volatile int n=7; return n; }
