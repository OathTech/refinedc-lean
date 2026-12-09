/* Convert exclusive ownership to sharing.
 * Contract: Reads the original value after explicitly sharing the location.
 * Reference: pinned RefinedC include/refinedc.h.
 */
#include <refinedc.h>
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "n : Int")]]
#else
[[rc::parameters("p : loc", "n : Z")]]
#endif
[[rc::args("p @ &own<n @ int<i32>>")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("shr p : n @ int<i32>")]]
int share(int *p) { rc_share(*p); return *p; }
