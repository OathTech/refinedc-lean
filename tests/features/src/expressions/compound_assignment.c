/* compound assignment.
 * Contract: Returns exactly 7; dead expressions must remain unevaluated where present.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("{7} @ int<i32>")]]
int compound_assignment(void) { int n = 4; n += 3; return n; }
