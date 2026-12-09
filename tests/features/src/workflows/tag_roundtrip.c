/* Full tag/read-tag/untag round trip from examples/tagged_ptr.c.
 * Contract: preserves the owned pointee seven and observes tag one as 71.
 * Every helper body is required; no trusted helper contracts.
 */
#include <stddef.h>
#include <stdint.h>
#include <refinedc.h>
#define TAG_SIZE 3ULL
#define TAG_MOD (1ULL << TAG_SIZE)
#define TAG_MASK (TAG_MOD - 1)
//@rc::import tagged_ptr_extra from feature_suite.src.workflows.tag_roundtrip (for proofs only)
#ifdef REFINEDC_LEAN
//@rc::import GroundBounds from RefinedC.LeanSupport (for proofs only)
//@rc::inlined notation "TAG_MOD" => (8 : Nat)
#else
//@rc::inlined Notation TAG_MOD := (8%nat) (only parsing).
#endif
#ifdef REFINEDC_LEAN
[[rc::parameters("r: {loc × Int}", "ty: {RefinedType GF}", "v: val")]]
[[rc::args("at_value<v, r @ &tagged<TAG_MOD, ty>>")]]
[[rc::requires("[type_alive_own ty]")]]
[[rc::returns("{r.2} @ int<u8>")]]
[[rc::ensures("v : r @ &tagged<TAG_MOD, ty>", "{0 ≤ r.2 ∧ r.2 < TAG_MOD}")]]
[[rc::tactics("liAllGoals (liRw [Z_land_add_l]; solve_goal)")]]
#else
[[rc::parameters("r: {loc * Z}", "ty: type", "v: val")]]
[[rc::args("at_value<v, r @ &tagged<TAG_MOD, ty>>")]]
[[rc::requires("[type_alive_own ty]")]]
[[rc::returns("{r.2} @ int<u8>")]]
[[rc::ensures("v : r @ &tagged<TAG_MOD, ty>", "{0 ≤ r.2 < TAG_MOD}")]]
[[rc::tactics("all: rewrite Z_land_add_l; solve_goal.")]]
#endif
unsigned char tag_of(void* p){
  uintptr_t i = (uintptr_t) p;
  unsigned char t = i & TAG_MASK;
  return t;
}
#ifdef REFINEDC_LEAN
[[rc::parameters("r: {loc × Int}", "t: Int", "ty: {RefinedType GF}")]]
[[rc::args("r @ &tagged<TAG_MOD, ty>", "t @ int<u8>")]]
[[rc::requires("{0 ≤ t ∧ t < TAG_MOD}", "[type_alive_own ty]")]]
[[rc::returns("{(r.1, t)} @ &tagged<TAG_MOD, ty>")]]
[[rc::tactics("liAllGoals (liRw [Z_lor_land_not]; solve_goal)")]]
#else
[[rc::parameters("r: {loc * Z}", "t: Z", "ty: type")]]
[[rc::args("r @ &tagged<TAG_MOD, ty>", "t @ int<u8>")]]
[[rc::requires("{0 ≤ t < TAG_MOD}", "[type_alive_own ty]")]]
[[rc::returns("{(r.1, t)} @ &tagged<TAG_MOD, ty>")]]
[[rc::tactics("all: rewrite Z_lor_land_not; solve_goal.")]]
#endif
void* tag(void* p, unsigned char t){
  uintptr_t i = (uintptr_t) p;
  uintptr_t new_i = (i & ~ TAG_MASK) | t;
  void* q = copy_alloc_id(new_i, p);
  return q;
}
#ifdef REFINEDC_LEAN
[[rc::parameters("r: {loc × Int}", "ty: {RefinedType GF}")]]
[[rc::args("r @ &tagged<TAG_MOD, ty>")]]
[[rc::requires("[type_alive_own ty]")]]
[[rc::returns("{r.1} @ &own<ty>")]]
#else
[[rc::parameters("r: {loc * Z}", "ty: type")]]
[[rc::args("r @ &tagged<TAG_MOD, ty>")]]
[[rc::requires("[type_alive_own ty]")]]
[[rc::returns("{r.1} @ &own<ty>")]]
#endif
void* untag2(void* p){
  uintptr_t i = (uintptr_t) p;
  return copy_alloc_id(i - i % TAG_MOD, p);
}
[[rc::returns("{71} @ int<size_t>")]]
size_t tag_roundtrip(void) {
 size_t value=7;
 void *tagged=tag(&value,1);
 unsigned char observed=tag_of(tagged);
 size_t *recovered=(size_t *)untag2(tagged);
 return *recovered*10+observed;
}
