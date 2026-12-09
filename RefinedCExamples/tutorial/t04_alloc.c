/* Copied from upstream's tutorial/t04_alloc.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean
   back-end's spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — the loop invariant's
   `wand` over the typedef's type written with `ty_of_rty`, the member location with the port's `at{…}ₗ`; the
   `rc::tactics` holes are the author's text in Lean's tactic syntax (`talloc_array`'s and `tfree_array`'s second:
   upstream's one hole closes the call's divisibility `8 | n * size` by `nia` after `-Z.mod_divide`, which `omega`
   cannot — the divisibility through `Int.dvd_trans` from the requires' `↑size = n_1 * 8`, by `omega` linearly; their
   first hole's `simp only` unfolds `ly_align` alone, `ly_size` being a projection `simp` reduces by itself — the
   linter's unused-argument warning on `tfree_array` as printed); the headers talloc.h and talloc_internal.h beside this
   copy and include/spinlock.h are upstream's with their holes in Lean; the spinlock header's `rc::import spinlock_def`
   is written here (include/spinlock.h says why). The C and the annotation grammar are unchanged.
   */
#include <stddef.h>
#include <stdbool.h>
#include <refinedc.h>
#include <spinlock.h>
#include "talloc_internal.h"

//@rc::import spinlock_def from RefinedCExamples.examples.spinlock

 [[rc::global("alloc_state")]]
static struct alloc_state allocator_state;

 [[rc::tactics(// upstream's item: `keep_factor2_leq` is `lithium/base.v`'s, ported in `RefinedC/Lithium/base.lean`
   "liAllGoals (liTry (liApply has_layout_loc_trans' <;> (liTry done) <;> normalize_and_simpl_goal <;> (liTry done) <;> liApply keep_factor2_leq <;> liFirst | solve_goal | (liApply Nat.dvd_sub <;> liApply Int.natCast_dvd_natCast.mpr <;> liSimp only [ly_align, ly_align_log] <;> solve_goal)))")]]
void *talloc(size_t size) {

  [[rc::constraints("[initialized \"allocator_state\" ()]")]]
  while(1) {
    sl_lock(&allocator_state.lock);
    rc_unlock(allocator_state.data);


    alloc_entry_t *prev = &allocator_state.data;
    [[rc::block]]
    [[rc::exists("pc : loc")]]
    [[rc::inv_vars("prev : pc @ &own<alloc_entry_t>")]]
    [[rc::constraints("[global_allocator_state at{struct_alloc_state}ₗ \"data\" ◁ₗ wand (pc ◁ₗ ty_of_rty alloc_entry_t) (ty_of_rty alloc_entry_t)]")]]
    while(*prev != NULL) {
      alloc_entry_t cur = *prev;

      if(cur->size == size) {
        *prev = cur->next;
        sl_unlock(&allocator_state.lock);
        return cur;
      }
      if(cur->size >= size + sizeof(struct alloc_entry)) {
        cur->size -= size;
        void *ret = ((unsigned char*)cur + cur->size);
        sl_unlock(&allocator_state.lock);
        return ret;
      }

      prev = &cur->next;
    }

    sl_unlock(&allocator_state.lock);
  }

}

void tfree(size_t size, void *ptr) {
  if (size < sizeof(struct alloc_entry)) {
    // Too small to add to the list
    return;
  }

  struct alloc_entry *entry = ptr;
  entry->size = size;

  sl_lock(&allocator_state.lock);
  rc_unlock(allocator_state.data);

  entry->next = allocator_state.data;
  allocator_state.data = entry;

  sl_unlock(&allocator_state.lock);
}

void init_talloc() {
  sl_init(&allocator_state.lock);
  allocator_state.data = NULL;

  // The following used to be necessary but is not necessary anymore
  /* [[rc::constraints("own global_allocator_state : alloc_state")]] */
  /* rc_assert; */

  /* rc_share(allocator_state); */
}

 [[rc::tactics("liAllGoals (liTry (liUnfold layout_wf <;> liRw [Int.dvd_iff_emod_eq_zero] <;> liSimp only [ly_align] <;> liOmega))")]]
 [[rc::tactics("liAllGoals (liTry (liRw [Int.natCast_mul]; liExact Int.dvd_trans (Int.dvd_of_emod_eq_zero (by liOmega)) (Int.dvd_mul_left _ _)))")]]
void *talloc_array(size_t size, size_t n) {
  return talloc(n * size);
}

 [[rc::tactics("liAllGoals (liTry (liUnfold layout_wf <;> liRw [Int.dvd_iff_emod_eq_zero] <;> liSimp only [ly_align] <;> liOmega))")]]
 [[rc::tactics("liAllGoals (liTry (liRw [Int.natCast_mul]; liExact Int.dvd_trans (Int.dvd_of_emod_eq_zero (by liOmega)) (Int.dvd_mul_left _ _)))")]]
void tfree_array(size_t size, size_t n, void *ptr) {
  tfree(n * size, ptr);
}
