/* conditional.
 * Contract: Returns exactly 7; dead expressions must remain unevaluated where present.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("{7} @ int<i32>")]]
int conditional(void) { return 1 ? 7 : (1 / 0); }
