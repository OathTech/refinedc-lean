/* Copied from upstream's examples/talk_demo_alloc_full.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the
   Lean back-end's spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — Coq `nat` is
   `Nat`, `<=` is `≤`, upstream's inlined `P ? l : r` notation — `if bool_decide P then l else r`, a `bool` match — is
   written out as `bif decide P then l else r` in the two holes that use it (the dictionary's row), its `byte_layout`
   coercion is a Lean `Coe Nat layout` instance (the `uninit<a>` arguments coerce as upstream's do; `u8`'s layout is the
   port's `it_layout u8`), `Close Scope Z` has no Lean counterpart, upstream's `Notation Uninit` is a Lean `notation`;
   the spinlock header's `rc::import spinlock_def` is written here (include/spinlock.h says why). The C and the
   annotation grammar are unchanged. */
#include <stddef.h>
#include <stdbool.h>
#include <refinedc.h>
#include <spinlock.h>

//@rc::import spinlock_def from RefinedCExamples.examples.spinlock

//@rc::inlined
//@def byte_layout : Nat → layout := ly_set_size (it_layout u8)
//@instance : Coe Nat layout := ⟨byte_layout⟩
//@
//@notation "Uninit" => ∃ₜ n : Nat, uninit n
//@rc::end

// first show original code without annotations

struct [[rc::refined_by("a: Nat")]] mem_t {
  [[rc::field("a @ int<size_t>")]] size_t len;
  [[rc::field("&own<uninit<a>>")]] unsigned char* buffer;
};

[[rc::args   ("&own<mem_t>", "int<size_t>")]]
[[rc::returns("optional<&own<Uninit>, null>")]]
void* alloc_1(struct mem_t* d, size_t sz) {
  if(sz > d->len) return NULL;
  d->len -= sz;
  return d->buffer + d->len;
}

[[rc::parameters("n: Nat")]]
[[rc::args   ("&own<mem_t>", "n @ int<size_t>")]]
[[rc::returns("optional<&own<uninit<n>>, null>")]]
void* alloc_2(struct mem_t* d, size_t sz) {
  if(sz > d->len) return NULL;
  d->len -= sz;
  return d->buffer + d->len;
}

struct xy { char x, y; };

[[rc::args   ("&own<mem_t>")]]
void client_2(struct mem_t* d) {
  struct xy * s = alloc_2(d, sizeof(struct xy));
  if(s == NULL) { return; }
  s->x = 0;
}


[[rc::parameters("p : loc")]]
[[rc::args   ("p @ &own<mem_t>", "int<size_t>")]]
[[rc::returns("optional<&own<Uninit>, null>")]]
[[rc::ensures("own p : mem_t")]]
void* alloc_2_alt(struct mem_t* d, size_t sz) {
  if(sz > d->len) return NULL;
  d->len -= sz;
  return d->buffer + d->len;
}

[[rc::parameters("p : loc", "n: Nat")]]
[[rc::args   ("p @ &own<mem_t>", "n @ int<size_t>")]]
[[rc::returns("optional<&own<uninit<n>>, null>")]]
[[rc::ensures("own p : mem_t")]]
void* alloc_3(struct mem_t* d, size_t sz) {
  if(sz > d->len) return NULL;
  d->len -= sz;
  return d->buffer + d->len;
}

[[rc::parameters("a: Nat", "n: Nat", "p: loc")]]
[[rc::args   ("p @ &own<a @ mem_t>", "n @ int<size_t>")]]
[[rc::returns("{n ≤ a} @ optional<&own<uninit<n>>, null>")]]
[[rc::ensures("own p : {bif decide (n ≤ a) then a - n else a} @ mem_t")]]
void* alloc_full(struct mem_t* d, size_t sz) {
  if(sz > d->len) return NULL;
  d->len -= sz;
  return d->buffer + d->len;
}

[[rc::args   ("&own<mem_t>")]]
void client_full(struct mem_t* d) {
  struct xy * s = alloc_full(d, sizeof(struct xy));
  if(s == NULL) { return; }
  s->x = 0;
  struct xy * t = alloc_full(d, sizeof(struct xy));
  if(t == NULL) { return; }
  t->x = 0;
}

[[rc::parameters("a: Nat", "n: Nat", "p: loc")]]
[[rc::args   ("p @ &own<a @ mem_t>", "n @ int<size_t>")]]
[[rc::returns("{n ≤ a} @ optional<&own<uninit<n>>, null>")]]
[[rc::ensures("own p : {bif decide (n ≤ a) then a - n else a} @ mem_t")]]
void* alloc_from_start(struct mem_t* d, size_t sz) {
  if(sz > d->len) return NULL;
  d->len -= sz;
  unsigned char *res = d->buffer;
  d->buffer += sz;
  return res;
}
