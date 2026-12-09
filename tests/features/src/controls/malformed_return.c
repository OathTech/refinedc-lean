/* Malformed annotation control.
 * Contract: A malformed return annotation must not count as the intended exact-result proof.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
[[rc::returns("{6} @ int<")]]
int malformed_return(void) { return 5; }
