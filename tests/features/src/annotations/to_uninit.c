/* Explicit initialization weakening macro.
 * Contract: Returns ownership of the same storage after forgetting its value.
 * Reference: pinned RefinedC include/refinedc.h.
 */
#include <refinedc.h>
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "n : Int")]]
#else
[[rc::parameters("p : loc", "n : Z")]]
#endif
[[rc::args("p @ &own<n @ int<i32>>")]]
[[rc::ensures("own p : uninit<i32>")]]
void to_uninit(int *p) { rc_to_uninit(*p); }
