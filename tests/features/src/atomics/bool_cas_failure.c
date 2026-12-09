/* bool cas failure.
 * Contract: Checks the returned flag, resulting atomic value and expected-value update together.
 * Reference: pinned RefinedC examples/spinlock.c.
 */
#include <stdbool.h>
#include <stdatomic.h>
[[rc::returns("{1} @ int<i32>")]]
int bool_cas_failure(void) { atomic_bool n=0; bool expected=1; bool ok=atomic_compare_exchange_strong(&n,&expected,1); return !ok && !atomic_load(&n) && !expected; }
