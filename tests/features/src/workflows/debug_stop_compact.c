/* Explicit proof-state stop.
 * Contract: Identity with an intentional rc_stop before returning; inspect proof-state and source position.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
#include <refinedc.h>
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::returns("n @ int<i32>")]]
int debug_stop_compact(int n) { rc_stop(n); return n; }
