/* unfold integer.
 * Contract: Preserves the exact input through the explicit annotation macro.
 * Reference: pinned RefinedC include/refinedc.h.
 */
#include <refinedc.h>
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::returns("n @ int<i32>")]]
int unfold_integer(int n) { rc_unfold_int(n); return n; }
