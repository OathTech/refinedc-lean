/* Manual body proof interface.
 * Contract: Returns exactly five using an explicitly authored body theorem, not automatic-coverage credit.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
//@rc::import manual_body from feature_suite.src.extensions.manual (for proofs only)
[[rc::returns("{5} @ int<i32>")]]
[[rc::manual_proof("feature_suite.src.extensions.manual:manual_body, feature_manual_body")]]
int manual(void) { return 5; }
