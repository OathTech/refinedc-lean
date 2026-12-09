/* weak matching.
 * Contract: Checks allowed result, atomic contents and expected update; the weak case permits spurious failure.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
#include <stdbool.h>
#include <stdatomic.h>
[[rc::returns("{1} @ int<i32>")]]
int weak_matching(void) { atomic_bool n=0; bool expected=0; bool ok=atomic_compare_exchange_weak(&n,&expected,1); return ok ? (atomic_load(&n) && !expected) : (!atomic_load(&n) && !expected); }
