/* cas success.
 * Contract: Checks the local result only; memory-order preservation needs generated-code inspection.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
#include <stdatomic.h>
[[rc::returns("{1} @ int<i32>")]]
int cas_success(void) { atomic_int n=3; int expected=3; return atomic_compare_exchange_strong(&n,&expected,7); }
