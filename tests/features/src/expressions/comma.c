/* comma.
 * Contract: Returns exactly 3; dead expressions must remain unevaluated where present.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("{3} @ int<i32>")]]
int comma(void) { int n = 0; return (n = 3, n); }
