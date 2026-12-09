/* Atomic lock resource release.
 * Contract: Transfers P into the lock while preserving the same lock location and ownership mode.
 * Reference: pinned RefinedC examples/spinlock.c.
 */
#include <stdbool.h>
#include <stdatomic.h>
#ifdef REFINEDC_LEAN
struct [[rc::refined_by("P : {IProp GF}")]]
#else
struct [[rc::refined_by("P : {iProp Σ}")]]
#endif
lock_cell {
[[rc::field("atomic_bool<u8, True, P>")]]
atomic_bool flag;
};
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "beta : OwnState", "P : {IProp GF}")]]
#else
[[rc::parameters("p : loc", "beta : own_state", "P : {iProp Σ}")]]
#endif
[[rc::args("p @ &frac<beta, P @ lock_cell>")]]
[[rc::requires("[P]")]]
[[rc::ensures("frac beta p : P @ lock_cell")]]
void release(struct lock_cell *p) { atomic_store(&p->flag,0); }
