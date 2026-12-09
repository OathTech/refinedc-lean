/* Separate source client.
 * Contract: Uses the shared header contract; the two body proofs are separate, not a whole-program linking theorem.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
#include "provider.h"
[[rc::returns("{7} @ int<i32>")]]
int client(void) { return provider(); }
