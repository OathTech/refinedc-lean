/* thread fence.
 * Contract: Checks the local result only; memory-order preservation needs generated-code inspection.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
#include <stdatomic.h>
[[rc::returns("{7} @ int<i32>")]]
int thread_fence(void) { atomic_thread_fence(memory_order_seq_cst); return 7; }
