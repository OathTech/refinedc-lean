/* Adapted from RefinedC 2e89846b, examples/paper_example_2_2.c
   (BSD; see NOTICE.md). C, contracts and the ordered-tail loop invariant are
   preserved. The mathematical holes use Mathlib's finite multisets through
   RefinedC.Lithium.Multiset: {n} adds one occurrence and + sums multiplicities.
   The layout coercion retains the port's existing alignment policy. */
// Example of Section 2.2.

#include <stddef.h>
#include <stdbool.h>
#include <refinedc.h>
#include <spinlock.h>

//@rc::import spinlock_def from RefinedCExamples.examples.spinlock
//@rc::import Multiset from RefinedC.Lithium

// NOTE: alignment constraint hidden in a coercion.

//@rc::inlined
//@def layout_of_nat : Nat → layout := ly_set_size (layout_of struct_chunk)
//@instance : Coe Nat layout := ⟨layout_of_nat⟩
//@rc::end

typedef struct
[[rc::refined_by("s: {gmultiset Nat}")]]
[[rc::typedef("chunks_t:"
               "{s ≠ ∅} @ optional<&own<...>, null>")]]
[[rc::exists  ("n: Nat", "tail: {gmultiset Nat}")]]
[[rc::size    ("n")]]
[[rc::constraints("{s = {n} + tail}",
                  "{∀ k, k ∈ tail → n ≤ k}")]]
chunk {
  [[rc::field("n @ int<size_t>")]] size_t size;
  [[rc::field("tail @ chunks_t")]] struct chunk* next;
}* chunks_t;

[[rc::parameters("s: {gmultiset Nat}", "p: loc", "n: Nat")]]
[[rc::args      ("p @ &own<s @ chunks_t>", "&own<uninit<n>>",
                 "n @ int<size_t>")]]
[[rc::requires  ("{sizeof (layout_of struct_chunk) ≤ n}")]]
[[rc::ensures   ("own p : {{n} + s} @ chunks_t")]]
[[rc::tactics   ("liAllGoals multiset_solver")]]
void free(chunks_t* list, void* data, size_t sz) {
  chunks_t* cur = list;
  [[rc::exists  ("cp: loc", "cs: {gmultiset Nat}")]]
  [[rc::inv_vars("cur: cp @ &own<cs @ chunks_t>")]]
  [[rc::inv_vars("list:"
       "p @ &own<wand<{cp ◁ₗ ({n} + cs) @@ chunks_t},"
                     "{{n} + s} @ chunks_t>>")]]
  while(*cur != NULL) {
    if(sz <= (*cur)->size) break;
    cur = &(*cur)->next;
  }
  chunks_t entry = data;
  entry->size = sz; entry->next = *cur;
  *cur = entry;
}
