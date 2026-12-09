/* Pointer alignment observation.
 * Contract: Returns the alignment predicate for the original pointer and preserves its pointee.
 * Reference: pinned RefinedC examples/tagged_ptr.c.
 */
#include <stdint.h>
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "n : Int")]]
#else
[[rc::parameters("p : loc", "n : Z")]]
#endif
[[rc::args("p @ &own<n @ int<i32>>")]]
#ifdef REFINEDC_LEAN
[[rc::returns("{decide (aligned_to p 8)} @ boolean<i32>")]]
#else
[[rc::returns("{bool_decide (p `aligned_to` 8%nat)} @ boolean<i32>")]]
#endif
[[rc::ensures("own p : n @ int<i32>")]]
int alignment(int *p) { return (uintptr_t)p % 8 == 0; }
