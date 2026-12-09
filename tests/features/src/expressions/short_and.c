/* short and.
 * Contract: Returns exactly 0; dead expressions must remain unevaluated where present.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("{0} @ int<i32>")]]
int short_and(void) { return 0 && (1 / 0); }
