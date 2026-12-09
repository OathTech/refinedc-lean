/* Copied from upstream's examples/mpool.c (RefinedC 2e89846b; the file is Hafnium's, Apache-2.0 under its own header
   below, kept) for the Lean back-end's spec and proof files: the annotations' holes are rewritten in Lean syntax by
   hand — Coq `nat`/`Z`/`bool` are `Nat`/`Int`/`Bool`, `(…)%nat` and `(…)%Z` drop their scope (a `%Z` over `nat`
   variables is a `(… : Int)` ascription, L-zscope), `S n` is `n + 1`, `own_state` is `OwnState` and `Own` is `.Own`,
   stdpp's `` `quot` `` is the dictionary's `Z.quot`, `Z.to_nat` is `Int.toNat`, `(entry_size | size)` (the divisibility
   at `Z`, `entry_size` coerced) is `(entry_size : Int) ∣ size`, `` l `aligned_to` n `` is the port's `aligned_to l n`,
   `0 <= a < b` is `0 ≤ a ∧ a < b`, `bool_decide` is `decide`, `Is_true b` (a `bool` in a proposition) is `b = true`,
   `mpool_init_with_fallback`'s parameter `q : own_state`, which no annotation of the function uses, is `_q` (Lean's
   unused-variable linter would otherwise warn in the printed spec; the `_x` precedent), the binder `local` of the
   chunk's `rc::let` is `«local»` in the two holes that name it (Lean's reserved word, escaped as the printer escapes
   the binder: LEAN-PRINTER.md L-keyword; `mpool_init_from`'s parameter `from`, another reserved word, is named by no
   hole), `A → B ↔ C` is parenthesised `A → (B ↔ C)` (the dictionary's precedence row), the `@` of a Coq-term hole is
   the port's `@@`, the `;` of a struct's type list is `,`; the `rc::tactics` holes are the author's text in Lean's
   tactic syntax on the port's fronts (`all:` is `liAllGoals`, `try` is `liTry`, `rewrite` is `liRw`, `rewrite /c` is
   `liUnfold c`, `repeat progress` is `liRepeat`, `apply` is `liApply`, `by` adds `liAllGoals done`, Coq's
   `Nat.mul_sub_distr_r`/`Nat.mul_le_mono_r` are core's `Nat.sub_mul`/`Nat.mul_le_mul_right`) — where a step has no
   front in the port its upstream name stands: `etrans`, `eassumption`, `nia` and `destruct`, and lithium `base.v`'s
   `Z_distr_mul_sub_1` and `mul_le_mono_r_1` (not mirrored by the Lithium port's by-use rule,
   RefinedC/Lithium/CORRESPONDENCE.md), so `mpool_alloc_no_fallback` and `mpool_alloc_contiguous_no_fallback` stop at
   the first such name; the spinlock header's `rc::import spinlock_def` is written here (include/spinlock.h says why).
   The C and the annotation grammar are unchanged. */
/*
 * Copyright 2018 The Hafnium Authors.
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>
#include <refinedc.h>
#include <spinlock.h>

//@rc::import spinlock_def from RefinedCExamples.examples.spinlock

[[rc::parameters("p : loc", "size : loc", "align : Nat")]]
[[rc::args("&own<place<p>>", "align @ int<size_t>", "size @ &own<uninit<size_t>>")]]
[[rc::exists("diff : Int")]]
[[rc::returns("&own<place<{p +ₗ diff}>>")]]
[[rc::ensures("own size : diff @ int<size_t>", "{0 ≤ diff ∧ diff < align}", "{aligned_to (p +ₗ diff) align}")]]
unsigned char * round_pointer_up(unsigned char *p, size_t align, size_t *size);


typedef struct [[rc::parameters("entry_size: Nat")]]
               [[rc::refined_by("len: Nat")]]
               [[rc::typedef("mpool_chunk_t : {0 < len} @ optional<&own<...>>")]]
               [[rc::exists("size : Int", "next: Nat", "ly : layout")]]
               [[rc::let("local : Nat = {Int.toNat (Z.quot size entry_size)}")]]
               [[rc::size("ly")]]
               [[rc::constraints("{(entry_size : Int) ∣ size}", "{len = «local» + next}", "{«local» > 0}",
                                 "{ly = ly_with_align (Int.toNat size) entry_size}")]]
mpool_chunk {

  [[rc::field("size @ int<size_t>")]]
  size_t size;

  [[rc::field("next @ mpool_chunk_t<entry_size>")]]
  struct mpool_chunk *next_chunk;
}* mpool_chunk_t;

typedef struct [[rc::parameters("entry_size: Nat")]]
               [[rc::refined_by("len: Nat")]]
               [[rc::typedef("mpool_entry_t : {0 < len} @ optional<&own<...>>")]]
               [[rc::exists("nextlen: Nat")]]
               [[rc::constraints("{len = nextlen + 1}")]]
               [[rc::size("{ly_with_align entry_size entry_size}")]]
mpool_entry {

  [[rc::field("nextlen @ mpool_entry_t<entry_size>")]]
  struct mpool_entry *next;
}* mpool_entry_t;

/* #include "hf/mpool.h" */
struct [[rc::parameters("entry_size: Nat")]]
       [[rc::refined_by("entries: Nat")]]
       [[rc::exists("lid: lock_id")]]
       [[rc::constraints("{is_power_of_two entry_size}",
                         "{layout_of struct_mpool_entry ⊑ ly_with_align entry_size entry_size}",
                         "{layout_of struct_mpool_chunk ⊑ ly_with_align entry_size entry_size}")]]
mpool {

  [[rc::field("entry_size @ int<size_t>")]]
  size_t entry_size;

  [[rc::field("spinlock<lid>")]]
  struct spinlock lock;

  [[rc::field("tylocked_ex<lid, {\"locked\"}, entries, λ entries. ...>")]]
  struct [[rc::exists("entries_in_chunks: Nat", "entries_in_entry_list: Nat")]]
         [[rc::constraints("{entries = entries_in_chunks + entries_in_entry_list}")]]
    mpool_locked_inner {
    // Here it is important that entries is only propagated with we have an owned reference to
    // the mpool, but not for a shared reference. This is because when we have a shared reference
    // we cannot know how many entries are in the mpool, because it might be modified concurrently.

    [[rc::field("entries_in_chunks @ mpool_chunk_t<entry_size>")]]
    mpool_chunk_t chunk_list;
    [[rc::field("entries_in_entry_list @ mpool_entry_t<entry_size>")]]
    mpool_entry_t entry_list;
  } locked;

  // TODO: This should be "optional<&shr<mpool<entry_size>>>"
  [[rc::field("optional<&shr<∃ n. n @ mpool<entry_size>>>")]]
  struct mpool *fallback;
};


bool mpool_add_chunk(struct mpool *p, void *begin, size_t size);
void mpool_free(struct mpool *p, void *ptr);

/**
 * Initialises the given memory pool with the given entry size, which must be
 * at least the size of two pointers.
 *
 * All entries stored in the memory pool will be aligned to at least the entry
 * size.
 */
[[rc::parameters("p : loc", "entry_size : Nat")]]
[[rc::args("p @ &own<uninit<struct_mpool>>", "entry_size @ int<size_t>")]]
[[rc::requires("{layout_of struct_mpool_entry ⊑ ly_with_align entry_size entry_size}",
               "{layout_of struct_mpool_chunk ⊑ ly_with_align entry_size entry_size}",
               "{is_power_of_two entry_size}")]]
[[rc::ensures("own p : {0} @ mpool<entry_size>")]]
void mpool_init(struct mpool *p, size_t entry_size)
{
  p->entry_size = entry_size;
  p->locked.chunk_list = NULL;
  p->locked.entry_list = NULL;
  p->fallback = NULL;
  sl_init(&p->lock);
}

/**
 * Initialises the given memory pool by replicating the properties of `from`. It
 * also pulls the chunk and free lists from `from`, consuming all its resources
 * and making them available via the new memory pool.
 */
[[rc::parameters("p : loc", "entry_size : Nat", "q : OwnState", "entries : Nat", "from : loc")]]
[[rc::args("p @ &own<uninit<struct_mpool>>", "from @ &frac<q, entries @ mpool<entry_size>>")]]
[[rc::exists("rentries : Nat")]]
[[rc::ensures("own p : rentries @ mpool<entry_size>", "frac q from : {0} @ mpool<entry_size>",
              "{q = .Own → rentries = entries}")]]
void mpool_init_from(struct mpool *p, struct mpool *from)
{
  mpool_init(p, from->entry_size);

  sl_lock(&from->lock);
  rc_unlock(from->locked);

  p->locked.chunk_list = from->locked.chunk_list;
  p->locked.entry_list = from->locked.entry_list;
  p->fallback = from->fallback;

  from->locked.chunk_list = NULL;
  from->locked.entry_list = NULL;
  /* TODO: We can only reset the fallback if it is part of the lock */
  /* from->locked.fallback = NULL; */
  sl_unlock(&from->lock);
}

/**
 * Initialises the given memory pool with a fallback memory pool if this pool
 * runs out of memory.
 */
[[rc::parameters("p : loc", "entry_size : Nat", "_q : OwnState", "entries : Nat", "fallback : loc")]]
[[rc::args("p @ &own<uninit<struct_mpool>>", "fallback @ &shr<entries @ mpool<entry_size>>")]]
[[rc::ensures("own p : {0} @ mpool<entry_size>")]]
void mpool_init_with_fallback(struct mpool *p, struct mpool *fallback)
{
  mpool_init(p, fallback->entry_size);
  p->fallback = fallback;
}

/**
 * Finishes the given memory pool, giving all free memory to the fallback pool
 * if there is one.
 */
[[rc::parameters("p : loc", "n : Nat", "entry_size : Nat")]]
[[rc::args("p @ &own<n @ mpool<entry_size>>")]]
[[rc::ensures("own p : uninit<struct_mpool>")]]
void mpool_fini(struct mpool *p) {
  struct mpool_entry *entry;
  struct mpool_chunk *chunk;

  if (p->fallback == NULL) {
    return;
  }

  entry = p->locked.entry_list;
  chunk = p->locked.chunk_list;
  /* Merge the freelist into the fallback. */
  [[rc::inv_vars("entry : mpool_entry_t<entry_size>")]]
  [[rc::inv_vars("chunk : mpool_chunk_t<entry_size>")]]
  [[rc::inv_vars("p : p @ &own<struct<struct_mpool, entry_size @ int<size_t>, uninit<struct_spinlock>, uninit<struct_mpool_locked_inner>, &shr<∃ n. n @ mpool<entry_size>>>>")]]
  while (entry != NULL) {
    void *ptr1 = entry;
    entry = entry->next;
    mpool_free(p->fallback, ptr1);
  }

  /* Merge the chunk list into the fallback. */
  [[rc::inv_vars("entry : mpool_entry_t<entry_size>")]]
  [[rc::inv_vars("chunk : mpool_chunk_t<entry_size>")]]
  [[rc::inv_vars("p : p @ &own<struct<struct_mpool, entry_size @ int<size_t>, uninit<struct_spinlock>, uninit<struct_mpool_locked_inner>, &shr<∃ n. n @ mpool<entry_size>>>>")]]
  while (chunk != NULL) {
    void *ptr2 = chunk;
    size_t size = chunk->size;

    chunk = chunk->next_chunk;
    mpool_add_chunk(p->fallback, ptr2, size);
  }

  p->locked.chunk_list = NULL;
  p->locked.entry_list = NULL;
  p->fallback = NULL;
}


/**
 * Adds a contiguous chunk of memory to the given memory pool. The chunk will
 * eventually be broken up into entries of the size held by the memory pool.
 *
 * Only the portions aligned to the entry size will be added to the pool.
 *
 * Returns true if at least a portion of the chunk was added to pool, or false
 * if none of the buffer was usable in the pool.
 */
[[rc::parameters("p : loc", "q : OwnState", "n : Nat", "entry_size : Nat", "size : Int")]]
[[rc::args("p @ &frac<q, n @ mpool<entry_size>>",
           "&own<uninit<{ly_with_align (Int.toNat size) entry_size}>>",
           "size @ int<size_t>")]]
[[rc::requires("{(entry_size : Int) ∣ size}")]]
[[rc::returns("{decide (0 < size)} @ builtin_boolean")]]
[[rc::ensures("frac q p : {n + Int.toNat (Z.quot size entry_size)} @ mpool<entry_size>")]]
bool mpool_add_chunk(struct mpool *p, void *begin, size_t size)
{
  struct mpool_chunk *chunk;

  rc_unfold(p->entry_size);

  // no rounding necessary since begin is guaranteed to be aligned
  if (size == (size_t) 0) {
    return false;
  }

  chunk = begin;
  chunk->size = size;

  sl_lock(&p->lock);
  rc_unlock(p->locked);
  chunk->next_chunk = p->locked.chunk_list;
  p->locked.chunk_list = chunk;
  sl_unlock(&p->lock);

  return true;
}

/**
 * Allocates an entry from the given memory pool, if one is available. The
 * fallback will not be used even if there is one.
 */
[[rc::parameters("p : loc", "q : OwnState", "n : Nat", "entry_size : Nat")]]
[[rc::args("p @ &frac<q, n @ mpool<entry_size>>")]]
[[rc::exists("b : Bool")]]
[[rc::returns("b @ optional<&own<uninit<{ly_with_align entry_size entry_size}>>>")]]
[[rc::ensures("frac q p : {n - 1} @ mpool<entry_size>", "{q = .Own → (b = true ↔ 0 < n)}")]]
 [[rc::tactics("liAllGoals (liTry (liRw [Z_distr_mul_sub_1]; normalize_and_simpl_goal))")]]
 [[rc::tactics("liAllGoals ((liTry solve_goal) <;> (liTry (etrans; [done|])))")]]
 [[rc::tactics("liAllGoals (liTry (liUnfold ly_size; liSimp only []; liUnfold ly_size; liSimp only []; nia; liAllGoals done))")]]
static void *mpool_alloc_no_fallback(struct mpool *p)
{
  void *ret;
  struct mpool_chunk *chunk;
  struct mpool_chunk *new_chunk;

  /* Fetch an entry from the free list if one is available. */
  sl_lock(&p->lock);
  rc_unlock(p->locked);
  if (p->locked.entry_list != NULL) {
    struct mpool_entry *entry = p->locked.entry_list;

    p->locked.entry_list = entry->next;
    ret = entry;
    goto exit;
  }

  /* There was no free list available. Try a chunk instead. */
  chunk = p->locked.chunk_list;
  if (chunk == NULL) {
    /* The chunk list is also empty, we're out of entries. */
    ret = NULL;
    goto exit;
  }

  if (p->entry_size >= chunk->size) {
    p->locked.chunk_list = chunk->next_chunk;
  } else {
    new_chunk = (struct mpool_chunk *)((unsigned char *)chunk + p->entry_size);
    new_chunk->next_chunk = chunk->next_chunk;
    new_chunk->size = chunk->size - p->entry_size;
    p->locked.chunk_list = new_chunk;
  }

  ret = chunk;

exit:
  sl_unlock(&p->lock);

  return ret;
}

/**
 * Allocates an entry from the given memory pool, if one is available. If there
 * isn't one available, try and allocate from the fallback if there is one.
 */
[[rc::parameters("p : loc", "q : OwnState", "n : Nat", "entry_size : Nat")]]
[[rc::args("p @ &frac<q, n @ mpool<entry_size>>")]]
[[rc::exists("b : Bool")]]
[[rc::returns("b @ optional<&own<uninit<{ly_with_align entry_size entry_size}>>>")]]
[[rc::ensures("frac q p : {n - 1} @ mpool<entry_size>", "{q = .Own → 0 < n → b = true}")]]
void *mpool_alloc(struct mpool *p) {
  void *ret = mpool_alloc_no_fallback(p);
  if (ret != NULL) {
    return ret;
  }
  p = p->fallback;

  [[rc::inv_vars("p : optional<&shr<mpool<entry_size>>>")]]
  [[rc::constraints("frac q p : {n - 1} @ mpool<entry_size>", "{q = .Own → n = 0}")]]
  while (p != NULL) {
    ret = mpool_alloc_no_fallback(p);
    if (ret != NULL) {
      return ret;
    }
    p = p->fallback;
  }

  return NULL;
}

/**
 * Frees an entry back into the memory pool, making it available for reuse.
 *
 * This is meant to be used for freeing single entries. To free multiple
 * entries, one must call mpool_add_chunk instead.
 */
[[rc::parameters("p : loc", "q : OwnState", "n : Nat", "entry_size : Nat", "ptr : loc")]]
[[rc::args("p @ &frac<q, n @ mpool<entry_size>>", "ptr @ &own<uninit<{ly_with_align entry_size entry_size}>>")]]
[[rc::ensures("frac q p : {n + 1} @ mpool<entry_size>")]]
void mpool_free(struct mpool *p, void *ptr) {
  struct mpool_entry *e = ptr;

  /* Store the newly freed entry in the front of the free list. */
  sl_lock(&p->lock);
  rc_unlock(p->locked);
  e->next = p->locked.entry_list;
  p->locked.entry_list = e;
  sl_unlock(&p->lock);
}

/**
 * Allocates a number of contiguous and aligned entries. If a suitable
 * allocation could not be found, the fallback will not be used even if there is
 * one.
 */
[[rc::parameters("p : loc", "q : OwnState", "n : Nat", "entry_size : Nat", "count : Nat", "align : Nat")]]
[[rc::args("p @ &frac<q, n @ mpool<entry_size>>", "count @ int<size_t>", "align @ int<size_t>")]]
[[rc::requires("{(align * entry_size + count * entry_size : Int) ∈ size_t}", "{is_power_of_two align}")]]
[[rc::exists("n2 : Nat")]]
[[rc::returns("optional<&own<uninit<{ly_with_align (count * entry_size) (align * entry_size)}>>>")]]
[[rc::ensures("frac q p : n2 @ mpool<entry_size>")]]
[[rc::ensures("{q = .Own → n2 ≤ n}")]]
  [[rc::tactics("liAllGoals ((liTry (etrans; [eassumption|])) <;> liRepeat (liUnfold has_layout_loc ly_size; liSimp only []))")]]
  [[rc::tactics("liAllGoals ((liTry (liRw [← Nat.sub_mul])) <;> (liTry (liApply Nat.mul_le_mul_right)) <;> (liTry (liApply mul_le_mono_r_1)))")]]
  [[rc::tactics("liAllGoals (liTry (destruct o'; solve_goal; liAllGoals done))")]]
void *mpool_alloc_contiguous_no_fallback(struct mpool *p, size_t count, size_t align)
{
  struct mpool_chunk **prev;
  void *ret = NULL;

  align *= p->entry_size;

  sl_lock(&p->lock);
  rc_unlock(p->locked);

  /*
   * Go through the chunk list in search of one with enough room for the
   * requested allocation
   */
  prev = &p->locked.chunk_list;

  [[rc::block]]
  [[rc::exists("pc : loc", "p_chunks : loc",
               "entries_in_chunks2 : Nat",
               "entries_in_entry_list : Nat")]]
  [[rc::inv_vars("align : {align * entry_size} @ int<size_t>", "ret : null", "p : ∃ l. place<l>",
                 "prev : pc @ &own<entries_in_chunks2 @ mpool_chunk_t<entry_size>>")]]
  [[rc::constraints("[p at{struct_mpool}ₗ \"locked\" ◁ₗ struct struct_mpool_locked_inner [place p_chunks, entries_in_entry_list @@ mpool_entry_t entry_size]]")]]
  [[rc::constraints("own p_chunks : wand_ex<λ x. {pc ◁ₗ x @@ mpool_chunk_t entry_size}, λ x. ∃ entries_in_chunks1. {entries_in_chunks1 + x} @ mpool_chunk_t<entry_size> & {q = .Own → n = entries_in_chunks1 + entries_in_chunks2 + entries_in_entry_list}>")]]
  while (*prev != NULL) {
    unsigned char* start;
    struct mpool_chunk *new_chunk;
    struct mpool_chunk *chunk = *prev;
    size_t before_start;

    rc_learn_alignment(*chunk);
    /* Round start address up to the required alignment. */
    round_pointer_up((unsigned char *)chunk, align, &before_start);

    /*
     * Calculate where the new chunk would be if we consume the
     * requested number of entries. Then check if this chunk is big
     * enough to satisfy the request.
     */
    if (before_start + count * p->entry_size <= chunk->size) {
      size_t chunk_size = chunk->size;
      struct mpool_chunk *chunk_next = chunk->next_chunk;
      rc_to_uninit(*chunk);
      start = (unsigned char *)chunk + before_start;
      /* Remove the consumed area. */
      if (before_start + count * p->entry_size == chunk_size) {
        *prev = chunk_next;
      } else {
        new_chunk = (struct mpool_chunk *)(start + (count * p->entry_size));
        new_chunk->size = chunk_size - (before_start + count * p->entry_size);
        new_chunk->next_chunk = chunk_next;
        *prev = new_chunk;
      }

      /*
       * Add back the space consumed by the alignment
       * requirement, if it's big enough to fit an entry.
       */
      if (before_start >= p->entry_size) {
        chunk->next_chunk = *prev;
        *prev = chunk;
        chunk->size = before_start;
      }

      ret = (void *)start;
      break;
    }

    prev = &chunk->next_chunk;
  }

  sl_unlock(&p->lock);

  return ret;
}

/**
 * Allocates a number of contiguous and aligned entries. This is a best-effort
 * operation and only succeeds if such entries can be found in the chunks list
 * or the chunks of the fallbacks (i.e., the entry list is never used to satisfy
 * these allocations).
 *
 * The alignment is specified as the number of entries, that is, if `align` is
 * 4, the alignment in bytes will be 4 * entry_size.
 *
 * The caller can enventually free the returned entries by calling
 * mpool_add_chunk.
 */
[[rc::parameters("p : loc", "q : OwnState", "n : Nat", "entry_size : Nat", "count : Nat", "align : Nat")]]
[[rc::args("p @ &frac<q, n @ mpool<entry_size>>", "count @ int<size_t>", "align @ int<size_t>")]]
[[rc::requires("{(align * entry_size + count * entry_size : Int) ∈ size_t}", "{is_power_of_two align}")]]
[[rc::exists("n2 : Nat")]]
[[rc::returns("optional<&own<uninit<{ly_with_align (count * entry_size) (align * entry_size)}>>>")]]
[[rc::ensures("frac q p : n2 @ mpool<entry_size>")]]
[[rc::ensures("{q = .Own → n2 ≤ n}")]]
void *mpool_alloc_contiguous(struct mpool *p, size_t count, size_t align)
{
  void *ret = mpool_alloc_contiguous_no_fallback(p, count, align);

  if (ret != NULL) {
    return ret;
  }

  p = p->fallback;
  [[rc::exists("n2 : Nat")]]
  [[rc::inv_vars("p : optional<&shr<mpool<entry_size>>>")]]
  [[rc::constraints("frac q p : n2 @ mpool<entry_size>", "{q = .Own → n2 ≤ n}")]]
  while (p != NULL) {
    ret = mpool_alloc_contiguous_no_fallback(p, count, align);

    if (ret != NULL) {
      return ret;
    }

    p = p->fallback;

  }

  return NULL;
}
