/* Comma expression without nested assignment.
 * Contract: Returns the second operand of a comma expression.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::args("int<i32>")]]
[[rc::returns("{7} @ int<i32>")]]
int comma_pure(int n) { return (n,7); }
