/* generic.
 * Contract: Returns 7 if this C form is translated faithfully.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("{7} @ int<i32>")]]
int generic(void) { return _Generic(1, int: 7, default: 0); }
