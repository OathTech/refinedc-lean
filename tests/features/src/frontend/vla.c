/* vla.
 * Contract: Returns 7 if this C form is translated faithfully.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("{7} @ int<i32>")]]
int vla(void) { int n=2; int a[n]; a[0]=7; return a[0]; }
