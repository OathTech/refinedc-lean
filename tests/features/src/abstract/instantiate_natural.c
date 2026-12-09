/* Model instantiation at a call.
 * Contract: A concrete consumer instantiates the model type and preserves its exact local integer.
 * Reference: pinned RefinedC examples/tests.c.
 */
#include <refinedc.h>
[[rc::context("A : Type")]]
#ifdef REFINEDC_LEAN
[[rc::parameters("ty : {lvar \"tyl\" (A → RefinedType GF)}", "a : A", "p : loc")]]
#else
[[rc::parameters("ty : {lvar \"tyl\" (A → type)}", "a : A", "p : loc")]]
#endif
[[rc::args("p @ &own<{ty a}>")]]
[[rc::ensures("own p : {ty a}")]]
void preserve(void *p) {}
#ifdef REFINEDC_LEAN
[[rc::instantiate("A := Nat")]]
#else
[[rc::instantiate("A := nat")]]
#endif
[[rc::returns("{9} @ int<i32>")]]
int instantiate_natural(void) { int n=9;
#ifdef REFINEDC_LEAN
[[rc::constraints("[set_lvar \"tyl\" (fun z : Nat => z @@ (int (GF := GF) i32))]")]]
#else
[[rc::constraints("[set_lvar \"tyl\" (λ z : nat, z @ int i32)]")]]
#endif
rc_assert; preserve(&n); return n;
}
