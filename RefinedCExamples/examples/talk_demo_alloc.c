/* Copied from upstream's examples/talk_demo_alloc.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean
   back-end's spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — Coq `nat` is `Nat`,
   `<=` is `≤`, upstream's inlined `P ? l : r` notation is not used by this source's holes (its block is dropped with
   `Close Scope Z`), its `byte_layout` coercion is a Lean `Coe Nat layout` instance (the `uninit<a>` arguments coerce as
   upstream's do; `u8`'s layout is the port's `it_layout u8`), `Close Scope Z` has no Lean counterpart, upstream's
   `Notation Uninit` is a Lean `notation` (unused by this source's annotations, kept as upstream keeps it); the spinlock
   header's `rc::import spinlock_def` is written here (include/spinlock.h says why). The C and the annotation grammar
   are unchanged. */
#include <stddef.h>
#include <stdbool.h>
#include <refinedc.h>
#include <spinlock.h>

//@rc::import spinlock_def from RefinedCExamples.examples.spinlock

//@rc::inlined
//@-- (upstream: `Definition byte_layout : nat → layout := ly_set_size u8.`, commented out there too)
//@def byte_layout : Nat → layout := mk_array_layout (it_layout u8)
//@instance : Coe Nat layout := ⟨byte_layout⟩
//@
//@notation "Uninit" => ∃ₜ n : Nat, uninit n
//@rc::end












struct [[rc::refined_by("a: Nat")]] mem_t {
  [[rc::field("a @ int<size_t>")]] size_t len;
  [[rc::field("&own<uninit<a>>")]] unsigned char* buffer;
};

[[rc::parameters("p : loc", "a : Nat", "n : Nat")]]
[[rc::args   ("p @ &own<a @ mem_t>", "n @ int<size_t>")]]
[[rc::requires("{n ≤ a}")]]
[[rc::returns("&own<uninit<n>>")]]
[[rc::ensures("own p : {a - n} @ mem_t")]]
void* alloc(struct mem_t* d, size_t sz) {
  assert(sz <= d->len);
  d->len -= sz;
  return d->buffer + d->len;
}


[[rc::args("&own<{10} @ mem_t>")]]
[[rc::returns("{2} @ int<u8>")]]
char client(struct mem_t* d) {
  char *a = alloc(d, 3);
  a[0] = 0; a[1] = 1; a[2] = 2;
  char *x = a + 2;
  return *x;
}















/*
  Old instructions:
(emacs copy to register: C-x r s 1/2, insert from register: C-x r i 1/2)

change spec of alloc:
[[rc::args   ("&own<mem_t>", "int<size_t>")]]
[[rc::returns("optional<&own<Uninit>, null>")]]

->

change spec of client:
[[rc::args("&own<mem_t>")]]

->

change spec of alloc:
[[rc::parameters("n : nat")]]
[[rc::args   ("&own<mem_t>", "n @ int<size_t>")]]
[[rc::returns("optional<&own<uninit<n>>, null>")]]

->
add to body of client:
  struct xy * t = alloc(d, sizeof(struct xy));
  if(t == NULL) { return; }
  t->x = 0;

->

change spec of alloc:
[[rc::parameters("p : loc", "n : nat")]]
[[rc::args   ("p @ &own<mem_t>", "n @ int<size_t>")]]
[[rc::returns("optional<&own<uninit<n>>, null>")]]
[[rc::ensures("own p : mem_t")]]

->
change body of alloc:
  void *r = d->buffer;
  d->buffer += sz;
  return r;

*/
