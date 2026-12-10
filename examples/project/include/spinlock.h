#ifndef SPINLOCK_H
#define SPINLOCK_H
/* Copied from upstream's examples/include/spinlock.h (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean port's
   example project: the specifications of the lock `src/spinlock.c` implements. Its `rc::context` names the
   typing package's `LockG` class, `own_state` is the typing package's `OwnState`. The C and the annotation grammar are upstream's; the annotations' holes are
   rewritten in Lean syntax by hand (docs/SETUP.md, "Coming from RefinedC", names the substitutions). */
#include <stddef.h>
#include <stdatomic.h>

//@rc::require ExampleProject.src.spinlock
//@rc::context [LockG GF]

struct spinlock {
    atomic_bool lock;
};

[[rc::parameters("p : loc")]]
[[rc::args("p @ &own<uninit<struct_spinlock>>")]]
[[rc::exists("gamma : lock_id")]]
[[rc::ensures("own p : spinlock<gamma>")]]
void sl_init(struct spinlock* lock);


[[rc::parameters("p : loc", "gamma : lock_id", "beta : OwnState")]]
[[rc::args("p @ &frac<beta, spinlock<gamma>>")]]
[[rc::ensures("frac beta p : spinlock<gamma>", "[lock_token gamma []]")]]
void sl_lock(struct spinlock* lock);


[[rc::parameters("p : loc", "gamma : lock_id", "beta : OwnState")]]
[[rc::args("p @ &frac<beta, spinlock<gamma>>")]]
[[rc::requires("[lock_token gamma []]")]]
[[rc::ensures("frac beta p : spinlock<gamma>")]]
void sl_unlock(struct spinlock* lock);

// Locks both a and b in a determinitic order (used to avoid deadlocks).
[[rc::parameters("p1 : loc", "gamma1 : lock_id", "beta1 : OwnState")]]
[[rc::parameters("p2 : loc", "gamma2 : lock_id", "beta2 : OwnState")]]
[[rc::args("p1 @ &frac<beta1, spinlock<gamma1>>")]]
[[rc::args("p2 @ &frac<beta2, spinlock<gamma2>>")]]
[[rc::ensures("frac beta1 p1 : spinlock<gamma1>", "[lock_token gamma1 []]")]]
[[rc::ensures("frac beta2 p2 : spinlock<gamma2>", "[lock_token gamma2 []]")]]
void sl_lock_both(struct spinlock* a, struct spinlock* b);

// Same but with implementation assuming locks to be in the same allocaiton.
[[rc::parameters("p1 : loc", "gamma1 : lock_id", "beta1 : OwnState")]]
[[rc::parameters("p2 : loc", "gamma2 : lock_id", "beta2 : OwnState")]]
[[rc::args("p1 @ &frac<beta1, spinlock<gamma1>>")]]
[[rc::args("p2 @ &frac<beta2, spinlock<gamma2>>")]]
[[rc::requires("{p1.1 = p2.1}")]]
[[rc::ensures("frac beta1 p1 : spinlock<gamma1>", "[lock_token gamma1 []]")]]
[[rc::ensures("frac beta2 p2 : spinlock<gamma2>", "[lock_token gamma2 []]")]]
void sl_lock_both_same_prov(struct spinlock* a, struct spinlock* b);
#endif
