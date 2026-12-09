/* short or.
 * Contract: Returns exactly 1; dead expressions must remain unevaluated where present.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("{1} @ int<i32>")]]
int short_or(void) { return 1 || (1 / 0); }
