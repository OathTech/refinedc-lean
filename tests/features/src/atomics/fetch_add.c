/* fetch add.
 * Contract: Checks the local result only; memory-order preservation needs generated-code inspection.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
#include <stdatomic.h>
[[rc::returns("{1} @ int<i32>")]]
int fetch_add(void) { atomic_int n=3; int old=atomic_fetch_add(&n,1); return old==3 && atomic_load(&n)==4; }
