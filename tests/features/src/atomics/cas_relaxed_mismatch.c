/* cas relaxed mismatch.
 * Contract: Checks allowed result, atomic contents and expected update; the weak case permits spurious failure.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
#include <stdbool.h>
#include <stdatomic.h>
[[rc::returns("{1} @ int<i32>")]]
int cas_relaxed_mismatch(void) { atomic_bool n=0; bool expected=1; bool ok=atomic_compare_exchange_strong_explicit(&n,&expected,1,memory_order_seq_cst,memory_order_relaxed); return !ok && !atomic_load(&n) && !expected; }
