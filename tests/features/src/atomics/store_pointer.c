/* store pointer.
 * Contract: Checks the local result only; memory-order preservation needs generated-code inspection.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
#include <stdatomic.h>
[[rc::returns("{7} @ int<i32>")]]
int store_pointer(void) { atomic_int n=3; atomic_int *p=&n; atomic_store(p,7); return atomic_load(&n); }
