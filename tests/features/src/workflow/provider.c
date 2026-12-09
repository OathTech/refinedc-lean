/* Separate source provider.
 * Contract: Defines the exact-seven function used by the separate client source.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
[[rc::returns("{7} @ int<i32>")]]
int provider(void) { return 7; }
