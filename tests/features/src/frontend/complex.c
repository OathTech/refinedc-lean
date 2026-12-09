/* complex.
 * Contract: Returns 1 if this C form is translated faithfully.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("{1} @ int<i32>")]]
int complex(void) { double _Complex n=1.0; return n==1.0; }
