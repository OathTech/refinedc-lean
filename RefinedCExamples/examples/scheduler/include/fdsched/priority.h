#pragma once
/* Adapted from upstream's examples/scheduler/include/fdsched/priority.h (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt): the annotations are in Lean syntax, and the contracts are restated over a model of packet arrivals where upstream's rest on four axioms; the C is unchanged. RefinedCExamples/README.md says what the proofs are. */
#include <assert.h>
#include <stdint.h>
#include <stddef.h>

#if defined (__refinedc__)
#include "refinedc_builtins_specs.h"
#endif

/* let's support 256 priorities, with 0 being the highest priority */
typedef uint8_t priority_t;
#define NUM_PRIORITIES (UINT8_MAX + 1)

//@rc::import priority_extra from RefinedCExamples.examples.scheduler.src.fdsched
//@rc::import priority_proof from RefinedCExamples.examples.scheduler.src.fdsched (for proofs only)
//@rc::import priority_addition from RefinedCExamples.examples.scheduler.src.fdsched (for proofs only)

typedef struct
[[rc::refined_by("bitmap : {List Bool}")]]
[[rc::typedef("prio_bitmap_t : ...")]]
[[rc::constraints("{bitmap.length = Int.toNat num_priorities}")]]
prio_bitmap
/* a bitmap of "non-empty queue" indicators */
{
  [[rc::field("array<u64, {encode_prio_bitmap bitmap at_type int u64}>")]]
  uint64_t bits[4];
} prio_bitmap_t;

typedef int priority_search_t;

/* initialize the bitmap to all empty */
[[rc::parameters("p : loc")]]
[[rc::args("p @ &own<uninit<struct_prio_bitmap>>")]]
[[rc::ensures("own p : {empty_prio_bitmap} @ prio_bitmap_t")]]
[[rc::tactics("simp only [cleared_words, List.map_replicate]; apply clearing_step; omega")]]
[[rc::tactics("simp [cleared_words]")]]
[[rc::tactics("rw [show i = 4 by omega]; simp")]]

static inline
void prio_level_init(prio_bitmap_t *bm) {
  [[rc::exists("i : Nat")]]
  [[rc::inv_vars("lvl : i @ int<i32>")]]
  [[rc::inv_vars(
      "bm : p @ &own<struct<struct_prio_bitmap,array_p<u64, {cleared_words i at_type int "
      "u64}, {4}>>>")]]
  [[rc::constraints("{0 ≤ i ∧ i ≤ 4}")]]
  for(int lvl = 0; lvl < 4; lvl += 1) {
    bm->bits[lvl] = 0;
  }
}

/* find the maximum priority level with pending work, or return -1 */
[[rc::parameters("p : loc", "bm : {List Bool}")]]
[[rc::args("p @ &own<bm @ prio_bitmap_t>")]]
[[rc::requires("{bm.length = Int.toNat num_priorities}")]]
[[rc::returns("{find_highest_prio bm} @ int<i32>")]]
[[rc::ensures("own p : bm @ prio_bitmap_t")]]
[[rc::tactics("have := Z_least_significant_one_lower_bound y; change (-2147483648 : Int) ≤ _; omega")]]
[[rc::tactics("have := Z_least_significant_one_upper_bound y 64 (encode_prio_bitmap_bound "
              "(show (encode_prio_bitmap bm)[lvl.toNat]? = some y by assumption)); "
              "change _ ≤ (2147483647 : Int); omega")]]
[[rc::tactics("rw [highest_pending_priority_found (lvl := lvl) (x := y) "
              "(by assumption) (by assumption) (by assumption) (by assumption) (by omega)]; omega")]]
[[rc::tactics("apply highest_pending_priority_not_in_element (lvl := lvl) (x := y) <;> first | assumption | omega")]]
[[rc::tactics("symm; apply highest_pending_priority_not_found (lvl := lvl) <;> first | assumption | omega")]]
static inline
priority_search_t highest_pending_priority(prio_bitmap_t *bm) {
  int offset = -1;
  [[rc::exists("lvl : Int")]]
  [[rc::inv_vars("i : lvl @ int<i32>")]]
  [[rc::constraints("{0 ≤ lvl ∧ lvl ≤ 4}")]]
  [[rc::inv_vars("offset : {lvl * 64 - 1} @ int<i32>")]]
  [[rc::constraints("{∀ (j : Int), 0 ≤ j → j < lvl * 64 → bm[j.toNat]? = some false}")]]
  //bits up to offset are always false
  for (int i = 0; i < 4; i++) {
    int first_bit = __builtin_ffsll(bm->bits[i]);
    if (first_bit) {
      return first_bit + offset;
    } else {
      offset += 64;
    }
  }
  return -1;
}

/* predicate: did we find a non-empty priority level? */
[[rc::parameters("res : Int")]]
[[rc::args("res @ int<i32>")]]
[[rc::returns("{decide (res < 0)} @ boolean<i32>")]]
static inline
int priority_search_none_found(priority_search_t result) {
  return result < 0;
}

/* set the bit corresponding to the given priority */
[[rc::parameters("p : loc", "priority : Int", "bm : {List Bool}")]]
[[rc::args("p @ &own<bm @ prio_bitmap_t>", "priority @ int<u8>")]]
[[rc::ensures("own p : {<[Int.toNat priority := true]> bm} @ prio_bitmap_t")]]
[[rc::requires("{priority < num_priorities}", "{0 ≤ priority}")]]

[[rc::tactics("all_goals (first | exact priority_level_set_clear_rest bm priority true | "
              "apply priority_level_changed true <;> first | assumption | omega)")]]
static inline
void priority_level_set(prio_bitmap_t *bm, priority_t prio) {
  uint8_t word = prio / 64;
  uint8_t bit  = prio % 64;
  bm->bits[word] |= (((uint64_t) 1) << bit);
}

/* clear the bit corresponding to the given priority */
[[rc::parameters("p : loc", "priority : Int", "bm : {List Bool}")]]
[[rc::args("p @ &own<bm @ prio_bitmap_t>", "priority @ int<u8>")]]
[[rc::ensures("own p : {<[Int.toNat priority := false]> bm} @ prio_bitmap_t")]]
[[rc::requires("{priority < num_priorities}", "{0 ≤ priority}")]]

[[rc::tactics("all_goals (first | exact priority_level_set_clear_rest bm priority false | "
              "apply priority_level_changed false <;> first | assumption | omega)")]]
static inline
void priority_level_clear(prio_bitmap_t *bm, priority_t prio) {
  uint8_t word = prio / 64;
  uint8_t bit  = prio % 64;
  bm->bits[word] &= ~(((uint64_t) 1) << bit);
}
