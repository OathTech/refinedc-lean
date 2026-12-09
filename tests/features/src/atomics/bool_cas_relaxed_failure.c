/* bool cas relaxed failure.
 * Contract: Checks the returned flag, resulting atomic value and expected-value update together.
 * Reference: pinned RefinedC examples/spinlock.c.
 */
#include <stdbool.h>
#include <stdatomic.h>
[[rc::returns("{1} @ int<i32>")]]
int bool_cas_relaxed_failure(void) { atomic_bool n=0; bool expected=0; bool ok=atomic_compare_exchange_strong_explicit(&n,&expected,1,memory_order_seq_cst,memory_order_relaxed); return ok && atomic_load(&n) && !expected; }
