/* Copied from upstream's examples/ocaml_runtime.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean
   back-end's spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — the `rc::tactics` hole
   is the author's text in Lean's tactic syntax: upstream's `all: try by unfold_aligned_to; rewrite (Z.land_ones _ 1)
   //; apply Z.mod_divide; [done| etrans; [|done]]; solve_goal.` on the port's fronts — `unfold_aligned_to` the typing
   package's, `Z.land_ones` the port's lemma of that Coq name (`RefinedC.Caesium.Z.land_ones`, its `0 ≤ 1` premise by
   `liOmega` where ssreflect's `//` closed it; the goal's mask `1` first rewritten to `Z.ones 1` by `rfl`, since Lean's
   `rw` matches the lemma's `ones k` syntactically where Coq's `rewrite` unifies the closed `Z.ones 1` with `1` by
   conversion), `Z.mod_divide`'s direction core's `Int.emod_eq_zero_of_dvd`, `etrans; [|done]` on the divisibility the
   transitivity `Int.dvd_trans` with the context's hypothesis for its second premise, then `solve_goal`; the `done` of
   `by` is left out, since it never runs in this proof. The C and the annotation grammar are unchanged.
   */
#include <refinedc.h>
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

// "Native integer" types (defined in [caml/config.h].
typedef int64_t intnat;
typedef uint64_t uintnat;

// A value either represents:
// - an encoded integer (long),
// - an encoded pointer to a "block" (points to the first field),
// - a naked pointer (deprecated), pointing outside the OCaml heap.
/* typedef intnat value; */
typedef uintnat value;

// Longs vs blocks.
#define Is_long(x)   (((x) & 1) != 0)
#define Is_block(x)  (((x) & 1) == 0)

// Conversion from/to a Long (name format used everywhere: "to_from").
/* #define Val_long(x) ((intnat) (((uintnat)(x) << 1)) + 1) */
#define Val_long(x) ((value) (((uintnat)(x) << 1)) + 1)
#define Long_val(x) ((x) >> 1)

[[rc::requires("{True}")]]
[[rc::tactics("liAllGoals (liTry (unfold_aligned_to; liRw [show (1 : Int) = Z.ones 1 from rfl, Z.land_ones _ 1 (by liOmega)]; liApply Int.emod_eq_zero_of_dvd; liRefine Int.dvd_trans ?_ ‹_›; solve_goal))")]]
void client(){
  unsigned long large_int = 0xdeadbeef;
  unsigned int  small_int = 42;

  value v1 = (value) &large_int;
  value v2 = Val_long(small_int);

  assert(Is_block(v1));
  assert(Is_long(v2));

  unsigned long *large_int_ptr = (unsigned long *) v1;
  assert(Long_val(v2) == 42);
  assert(*large_int_ptr == 0xdeadbeef);
}
