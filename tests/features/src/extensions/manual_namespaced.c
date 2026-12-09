/* Manual proof in its ordinary module namespace.
 * Contract: Returns exactly five using the theorem from the named side module.
 * Reference: pinned RefinedC ANNOTATIONS.md (manual_proof).
 * Contrast: manual.c uses a Lean root-level theorem as a name-resolution workaround.
 */
//@rc::import manual_namespaced_body from feature_suite.src.extensions.manual_namespaced (for proofs only)
[[rc::returns("{5} @ int<i32>")]]
[[rc::manual_proof("feature_suite.src.extensions.manual_namespaced:manual_namespaced_body, feature_manual_body")]]
int manual_namespaced(void) { return 5; }
