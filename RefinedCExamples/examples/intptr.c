/* Copied from upstream's examples/intptr.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean back-end's
   spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — Coq `Z` is `Int`, `` `min` `` is
   the function `min`, upstream's inlined `P ? l : r` notation — `if bool_decide P then l else r`, a `bool` match — is
   written out as `bif decide P then l else r` in the one hole that used it (the counterparts' spelling of upstream's
   `if` on `bool`, `RefinedC/Tactics/Reduction.lean`'s `bif` rule; `examples/paper_example_2_1.c`'s copy writes the Prop
   `if`, which closes there and left `min_ptr_val2` at a side condition over `Bool.rec` here), `l.2` stays (the port's
   `loc` is `prov × addr`). The C and the annotation grammar are unchanged.
   */
#include <refinedc.h>
#include <stdint.h>
#include <stddef.h>


/**** Casting a pointer to an integer ***************************************/

// Cast a pointer to an integer, keeping the provenance.
[[rc::parameters("l : loc")]]
[[rc::args("l @ &own<int<i32>>")]]
[[rc::returns("l @ intptr<uintptr_t>")]]
uintptr_t int_ptr1(int* p){
  uintptr_t i = (uintptr_t) p;
  // return (i + 0); ← Does not work (provenance dropped by arithmetic).
  return i;
}

// Cast a pointer to an integer, but losing the provenance.
[[rc::parameters("l : loc")]]
[[rc::args("l @ &own<int<i32>>")]]
[[rc::returns("{l.2} @ int<uintptr_t>")]]
uintptr_t int_ptr2(int* p){
  uintptr_t i = (uintptr_t) p;
  return i;
}

// Cast a pointer to an integer, but losing the provenance.
[[rc::parameters("l : loc")]]
[[rc::args("l @ &own<int<i32>>")]]
[[rc::returns("{l.2} @ int<uintptr_t>")]]
uintptr_t int_ptr3(int* p){
  uintptr_t i = (uintptr_t) p;
  return i + 0; // ← We can do arithmetic (provenance not required).
}

// Weird function working on integers obtained from pointers.
[[rc::parameters("p1 : loc", "p2 : loc")]]
[[rc::args("p1 @ &own<int<i32>>", "p2 @ &own<int<i32>>")]]
[[rc::returns("{min p1.2 p2.2} @ int<uintptr_t>")]]
uintptr_t min_ptr_val1(int *p1, int *p2){
  uintptr_t i1 = (uintptr_t) p1;
  uintptr_t i2 = (uintptr_t) p2;

  if(i1 <= i2){
    return i1;
  }

  return i2;
}

// The same but keeping the provenance.
[[rc::parameters("p1 : loc", "p2 : loc")]]
[[rc::args("p1 @ &own<int<i32>>", "p2 @ &own<int<i32>>")]]
[[rc::returns("{bif decide (p1.2 ≤ p2.2) then p1 else p2} @ intptr<uintptr_t>")]]
uintptr_t min_ptr_val2(int *p1, int *p2){
  uintptr_t i1 = (uintptr_t) p1;
  uintptr_t i2 = (uintptr_t) p2;

  if(i1 <= i2){
    return i1;
  }

  return i2;
}

// Checking that casting a pointer to an integer allows
// deterministic comparison of the address
// (e.g. CompCertS does not support this)
[[rc::ensures("[True]")]]
void pointer_to_integer_comp_det () {
  int x = 0;
  int y = 0;
  uintptr_t i = (uintptr_t)&x;
  uintptr_t j = (uintptr_t)&y;

  if (i < j) { y = 10; }
  else       { x = 10; }

  if (i < j) { assert(y == 10); assert(x == 0); }
  else       { assert(x == 10); assert(y == 0); }
}

/**** Casting an integer to a pointer ***************************************/

// Simple roundtrip cast.
[[rc::parameters("p : loc")]]
[[rc::args("p @ &own<int<i32>>")]]
[[rc::returns("p @ &own<place<p>>")]]
int* roundtrip1(int* p){
  uintptr_t i = (uintptr_t) p;
  void *q = (void*) i; // ← The provenance transfered back.
  return q;
}

// Roundtrip cast with dummy arithmetic.
[[rc::parameters("p : loc")]]
[[rc::args("p @ &own<int<i32>>")]]
[[rc::exists("id : prov")]] // ← Only ∃ on provenance.
[[rc::returns("{(id, p.2)} @ &own<place<{(id, p.2)}>>")]]
int* roundtrip2(int* p){
  uintptr_t i = (uintptr_t) p;
  void *q = (void*) (i + 0); // ← The provenance is lost here.
  return q;
}

// Roundtrip cast with dummy arithmetic and provenance recovery.
[[rc::parameters("p : loc", "n : Int")]]
[[rc::args("p @ &own<n @ int<i32>>")]]
[[rc::returns("p @ &own<n @ int<i32>>")]]
int* roundtrip3(int* p){
  uintptr_t i = (uintptr_t) p;
  uintptr_t k = i + 0; // ← The provenance is lost here.
  return copy_alloc_id(k, p); // ← Copy provenance from [p].
}

// Roundrip cast with flow of ownership.
[[rc::parameters("l : loc", "n : Int")]]
[[rc::args("l @ &own<n @ int<i32>>")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("own l : n @ int<i32>")]]
int roundtrip_and_read1(int* p){
  uintptr_t i = (uintptr_t) p;
  int *q = (int*) i;
  int r = *q;
  return r;
}

// Roundrip cast with flow of ownership and provenance recovery.
[[rc::parameters("l : loc", "n : Int")]]
[[rc::args("l @ &own<n @ int<i32>>")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("own l : n @ int<i32>")]]
int roundtrip_and_read2(int *p){
  uintptr_t i = (uintptr_t) p;
  uintptr_t j = i * 1;
  int *q = (int*) copy_alloc_id(j, p);
  int r = *q;
  return r;
}

// Small variation in syntax (for testing).
[[rc::parameters("p : loc", "n : Int")]]
[[rc::args("p @ &own<n @ int<i32>>")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("own p : n @ int<i32>")]]
int roundtrip_and_read3(int *p){
  uintptr_t i = (uintptr_t) p;
  int *q = (int*) copy_alloc_id(i * 1, p);
  return *q;
}

// Another variant of the same example.
[[rc::parameters("p : loc", "n : Int")]]
[[rc::args("p @ &own<n @ int<i32>>")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("own p : n @ int<i32>")]]
int roundtrip_and_read4(int* p){
  uintptr_t i = (uintptr_t) p;
  uintptr_t j = i * 1;
  int *q = (int*) copy_alloc_id(j, p);
  return *q;
}

[[rc::returns("{0} @ int<i32>")]]
int roundtrip_and_read_past_the_end() {
  int x[1];
  x[0] = 0;
  int *p = x + 1;
  int *q = (int*)((uintptr_t)p) - 1;
  return *q;
}

[[rc::returns("{0} @ int<i32>")]]
int roundtrip_and_read_past_the_end_copy_alloc_id() {
  int x[1];
  x[0] = 0;
  int *p = x + 1;
  uintptr_t pi = (uintptr_t)p + 0;
  int *q = (int*)copy_alloc_id(pi, &x) - 1;
  return *q;
}

/**** Casting NULL and function pointers ***************************************/

[[rc::returns("{0} @ int<i32>")]]
int cast_NULL() {
  return (int) NULL;
}

// TODO: add casting for function pointers
