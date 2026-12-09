/* preincrement.
 * Contract: Returns exactly 5; dead expressions must remain unevaluated where present.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("{5} @ int<i32>")]]
int preincrement(void) { int n = 4; return ++n; }
