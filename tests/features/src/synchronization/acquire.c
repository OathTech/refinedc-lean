/* Atomic lock resource acquisition.
 * Contract: Preserves the lock location/mode and obtains resource P on loop exit; no fairness or termination claim.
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
[[rc::ensures("frac beta p : P @ lock_cell", "[P]")]]
void acquire(struct lock_cell *p) { bool expected=0;
[[rc::inv_vars("expected : false @ builtin_boolean")]]
while(!atomic_compare_exchange_strong(&p->flag,&expected,1)) { expected=0; }
}
