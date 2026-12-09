/* Copied from upstream's examples/tagged_ptr.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean
   back-end's spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — Coq `Z`/`type` are
   `Int`/`RefinedType GF`, `loc * Z` is `loc × Int`, `0 ≤ a < b` is `0 ≤ a ∧ a < b`, `bool_decide` is `decide`, `` l
   `aligned_to` 8%nat `` is the port's `aligned_to l 8`, the inlined `Notation TAG_MOD := (8%nat) (only parsing).` is a
   Lean `notation` for `(8 : Nat)`; the side file tagged_ptr_extra.lean beside this copy is upstream's
   tagged_ptr_extra.v in Lean (the `rc::import … (for proofs only)` below, as upstream's); the `rc::tactics` holes are
   the author's text in Lean's tactic syntax on the port's fronts (`all:` is `liAllGoals`, `rewrite L` is `liRw [L]`,
   `split` is `liSplit`). The C and the annotation grammar are unchanged.
   */
#include <stddef.h>
#include <stdint.h>
#include <refinedc.h>

//@rc::import tagged_ptr_extra from RefinedCExamples.examples.tagged_ptr (for proofs only)
//@rc::import GroundBounds from RefinedC.LeanSupport (for proofs only)
#define TAG_SIZE 3ULL
#define TAG_MOD  (1ULL << TAG_SIZE)
#define TAG_MASK (TAG_MOD - 1)

//@rc::inlined notation "TAG_MOD" => (8 : Nat)

[[rc::parameters("r: {loc × Int}", "ty: {RefinedType GF}", "v: val")]]
[[rc::args("at_value<v, r @ &tagged<TAG_MOD, ty>>")]]
[[rc::requires("[type_alive_own ty]")]]
[[rc::returns("{r.2} @ int<u8>")]]
[[rc::ensures("v : r @ &tagged<TAG_MOD, ty>", "{0 ≤ r.2 ∧ r.2 < TAG_MOD}")]]
[[rc::tactics("liAllGoals (liRw [Z_land_add_l]; solve_goal)")]]
unsigned char tag_of(void* p){
  uintptr_t i = (uintptr_t) p;
  unsigned char t = i & TAG_MASK;
  return t;
}

[[rc::parameters("r: {loc × Int}", "t: Int", "ty: {RefinedType GF}")]]
[[rc::args("r @ &tagged<TAG_MOD, ty>", "t @ int<u8>")]]
[[rc::requires("{0 ≤ t ∧ t < TAG_MOD}", "[type_alive_own ty]")]]
[[rc::returns("{(r.1, t)} @ &tagged<TAG_MOD, ty>")]]
[[rc::tactics("liAllGoals (liRw [Z_lor_land_not]; solve_goal)")]]
void* tag(void* p, unsigned char t){
  uintptr_t i = (uintptr_t) p;
  uintptr_t new_i = (i & ~ TAG_MASK) | t;
  void* q = copy_alloc_id(new_i, p);
  return q;
}

[[rc::parameters("r: {loc × Int}", "ty: {RefinedType GF}")]]
[[rc::args("r @ &tagged<TAG_MOD, ty>")]]
[[rc::requires("[type_alive_own ty]")]]
[[rc::returns("{r.1} @ &own<ty>")]]
void* untag(void* p){
  return tag(p, 0);
}

[[rc::parameters("r: {loc × Int}", "ty: {RefinedType GF}")]]
[[rc::args("r @ &tagged<TAG_MOD, ty>")]]
[[rc::requires("[type_alive_own ty]")]]
[[rc::returns("{r.1} @ &own<ty>")]]
void* untag2(void* p){
  uintptr_t i = (uintptr_t) p;
  return copy_alloc_id(i - i % TAG_MOD, p);
}

[[rc::returns("{0} @ int<size_t>")]]
size_t test(){
  size_t x = 0;

  void *tp = tag(&x, 1);
  assert(tag_of(tp) == 1);

  size_t *px = (size_t *) untag(tp);
  return *px;
}

[[rc::parameters("l: loc", "n: Int")]]
[[rc::args("l @ &own<n @ int<i32>>")]]
[[rc::returns("{decide (aligned_to l 8)} @ boolean<i32>")]]
[[rc::ensures("own l : n @ int<i32>")]]
[[rc::tactics("liAllGoals (unfold_aligned_to; liSplit; solve_goal)")]]
int is_aligned(void* p){
  uintptr_t i = (uintptr_t) p;
  return i % TAG_MOD == 0;
}
