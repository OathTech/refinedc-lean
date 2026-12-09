/* sizeof.
 * Contract: Returns exactly 4; dead expressions must remain unevaluated where present.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("{4} @ int<i32>")]]
int sizeof_case(void) { return sizeof(int); }
