/* predecrement.
 * Contract: Returns exactly 3; dead expressions must remain unevaluated where present.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("{3} @ int<i32>")]]
int predecrement(void) { int n = 4; return --n; }
