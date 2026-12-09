/* trusted body.
 * Contract: This body must not be reported as a verified exact-result theorem.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
[[rc::trust_me]]
[[rc::returns("{6} @ int<i32>")]]
int trusted(void) { return 5; }
