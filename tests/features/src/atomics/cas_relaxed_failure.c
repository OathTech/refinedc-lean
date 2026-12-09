/* cas relaxed failure.
 * Contract: Checks the local result only; memory-order preservation needs generated-code inspection.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
#include <stdatomic.h>
[[rc::returns("{1} @ int<i32>")]]
int cas_relaxed_failure(void) { atomic_int n=3; int expected=3; return atomic_compare_exchange_strong_explicit(&n,&expected,7,memory_order_seq_cst,memory_order_relaxed); }
