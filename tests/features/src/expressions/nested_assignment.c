/* nested assignment.
 * Contract: Returns exactly 6; dead expressions must remain unevaluated where present.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("{6} @ int<i32>")]]
int nested_assignment(void) { int n = 0; int m = (n = 3); return n + m; }
