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
[[rc::instantiate("A := Int")]]
#else
[[rc::instantiate("A := Z")]]
#endif
[[rc::returns("{7} @ int<i32>")]]
int instantiate_integer(void) { int n=7;
#ifdef REFINEDC_LEAN
[[rc::constraints("[set_lvar \"tyl\" (fun z : Int => z @@ (int (GF := GF) i32))]")]]
#else
[[rc::constraints("[set_lvar \"tyl\" (λ z : Z, z @ int i32)]")]]
#endif
rc_assert; preserve(&n); return n;
}
