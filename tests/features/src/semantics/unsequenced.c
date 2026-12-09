/* Unsequenced modification control.
 * Contract: Deliberately unsequenced writes; must not count as a proof of defined C behavior.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("int<i32>")]]
int unsequenced(void) { int n=0; return n++ + n++; }
