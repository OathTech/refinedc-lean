/* SPDX-License-Identifier: GPL-2.0-only */
/* Copied from upstream's linux/pkvm/include/nvhe/spinlock.h (RefinedC 2e89846b; this file GPL-2.0-only as its SPDX
   line says; see RefinedCExamples/linux/LICENSE.md) for the Lean back-end: the
   annotations' holes are rewritten in Lean syntax by hand — the Coq path is the module root `RefinedCExamples`, the
   section's `{!lockG Σ} {!spinlockG Σ}` is the typing package's `[LockG GF]` and the side file's `[SpinlockG GF]`,
   Coq's `own_state` the typing package's `OwnState`; the side file's record `lock_id` shadows the typing package's
   `lock_id` (Coq's later import wins; Lean reports the two opened names as ambiguous), so the holes name it
   `spinlock_def.lock_id`, resolved through the module path's namespace. Upstream's `//@rc::import spinlock_def from
   refinedc.linux.pkvm.spinlock` is written in the source that includes this header (linux/pkvm/spinlock.c), as
   examples/include/spinlock.h's is. The C and the annotation grammar are unchanged. */

#ifndef __ARM64_KVM_NVHE_SPINLOCK_H__
#define __ARM64_KVM_NVHE_SPINLOCK_H__

#include <nvhe/types.h>

//@rc::require RefinedCExamples.linux.pkvm.spinlock
//@rc::context [LockG GF] [SpinlockG GF]

typedef struct hyp_spinlock {
#ifdef __AARCH64EB__
  _Atomic u16 next, owner;
#else
  _Atomic u16 owner, next;
#endif
} hyp_spinlock_t;

[[rc::parameters("p : loc")]]
[[rc::args("p @ &own<uninit<struct_hyp_spinlock>>")]]
[[rc::exists("id : {spinlock_def.lock_id}")]]
[[rc::ensures("own p : hyp_spinlock_t<id>")]]
static inline void hyp_spin_lock_init(hyp_spinlock_t *lock);

[[rc::parameters("p : loc", "id : {spinlock_def.lock_id}", "s : OwnState")]]
[[rc::args("p @ &frac<s, hyp_spinlock_t<id>>")]]
[[rc::ensures("frac s p : hyp_spinlock_t<id>", "[spinlock_token id []]")]]
static inline void hyp_spin_lock(hyp_spinlock_t *lock);

[[rc::parameters("p : loc", "id : {spinlock_def.lock_id}", "s : OwnState")]]
[[rc::args("p @ &frac<s, hyp_spinlock_t<id>>")]]
[[rc::requires("[spinlock_token id []]")]]
[[rc::ensures("frac s p : hyp_spinlock_t<id>")]]
static inline void hyp_spin_unlock(hyp_spinlock_t *lock);

#endif /* __ARM64_KVM_NVHE_SPINLOCK_H__ */
