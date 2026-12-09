/* Explicit logical assertion annotation.
 * Contract: Proves a bound at an intermediate program point and returns the input.
 * Reference: pinned RefinedC include/refinedc.h.
 */
#include <refinedc.h>
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::requires("{0 ≤ n}")]]
[[rc::returns("n @ int<i32>")]]
int assert_constraints(int n) {
[[rc::constraints("{0 ≤ n}")]]
rc_assert; return n;
}
