/* cas weak failure.
 * Contract: Checks the local result only; memory-order preservation needs generated-code inspection.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
#include <stdatomic.h>
[[rc::returns("{0} @ int<i32>")]]
int cas_weak_failure(void) { atomic_int n=3; int expected=4; return atomic_compare_exchange_weak(&n,&expected,7); }
