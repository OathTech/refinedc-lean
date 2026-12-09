/* logical not.
 * Contract: Returns exactly 1; dead expressions must remain unevaluated where present.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("{1} @ int<i32>")]]
int logical_not(void) { return !0; }
