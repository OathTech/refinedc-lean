/* Existential integer refinement.
 * Contract: An arbitrary integer is returned as an integer; no equality claim.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
[[rc::args("int<i32>")]]
[[rc::returns("int<i32>")]]
int unrefined(int n) { return n; }
