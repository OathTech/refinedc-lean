/* Copied from upstream's examples/spinlock.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean port's
   example project: the lock the paper example uses. Its two side files sit beside it —
   spinlock_def.lean (upstream's spinlock_def.v: the `spinlock` type and its typing instances) and spinlock_proof.lean
   (upstream's spinlock_proof.v: the manual proof of sl_init, named by the `rc::manual_proof` below). The C and the annotation grammar are upstream's; the annotations' holes are
   rewritten in Lean syntax by hand (docs/SETUP.md, "Coming from RefinedC", names the substitutions). */
#include <stdbool.h>
#include <spinlock.h>

//@rc::import spinlock_def from ExampleProject.src.spinlock
//@rc::import spinlock_proof from ExampleProject.src.spinlock (for proofs only)

 [[rc::manual_proof("ExampleProject.src.spinlock:spinlock_proof, type_sl_init")]]
void sl_init(struct spinlock* lock) {
   lock->lock = 0;
}

void sl_lock(struct spinlock* lock) {
  bool expected = 0;
  [[rc::inv_vars("expected : false @ builtin_boolean")]]
  while(atomic_compare_exchange_strong(&lock->lock, &expected, 1) == (bool)false) {
    expected = 0;
  }
}


void sl_unlock(struct spinlock* lock) {
  atomic_store(&lock->lock, 0);
}

// Original version from Hafnium (locks must come from the same allocation).
void sl_lock_both_same_prov(struct spinlock* a, struct spinlock* b) {
  if (a < b) {
		sl_lock(a);
		sl_lock(b);
	} else {
		sl_lock(b);
		sl_lock(a);
	}
}

// More general version allowing locks from different allocations.
void sl_lock_both(struct spinlock* a, struct spinlock* b) {
  if ((uintptr_t) a < (uintptr_t) b) {
		sl_lock(a);
		sl_lock(b);
	} else {
		sl_lock(b);
		sl_lock(a);
	}
}


