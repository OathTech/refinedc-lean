/* Chained relational operators.
 * Contract: Returns exactly 0; a > b > c compares the int result of a > b with c.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("{0} @ int<i32>")]]
int chained_comparison(void) { int a = 3; int b = 2; int c = 1; return a > b > c; }
