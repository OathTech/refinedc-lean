/* postdecrement.
 * Contract: Returns exactly 43, encoding both the old and final values; dead expressions must remain unevaluated where present.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("{43} @ int<i32>")]]
int postdecrement(void) { int n=4; int old=n--; return old*10+n; }
