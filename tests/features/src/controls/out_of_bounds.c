/* Undefined-behavior rejection control.
 * Contract: Deliberately unsafe; rejection is required and does not indicate missing support.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("int<i32>")]]
int out_of_bounds(void) { int a[2]; a[0]=3; a[1]=4; return a[2]; }
