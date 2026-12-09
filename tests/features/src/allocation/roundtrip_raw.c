/* Allocate and free raw storage.
 * Contract: Returns zero after freeing a successful allocation or handling null; conditional on allocator contracts.
 * Reference: pinned RefinedC include/refinedc_malloc.h.
 */
/* Deallocation contract.
 * Contract: Consumes the allocated object through the external free specification.
 * Reference: pinned RefinedC include/refinedc_malloc.h.
 */
#include <stddef.h>
#ifdef REFINEDC_LEAN
//@rc::import Malloc from refinedc.typing
//@rc::context [MallocG GF]
#else
//@rc::import malloc from refinedc.typing
//@rc::context `{!mallocG Σ}
#endif
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
[[rc::args("n @ int<size_t>")]]
[[rc::returns("optional<&own<malloced<n, uninit<{ly_max_align n.toNat}>>>, null>")]]
#else
[[rc::parameters("n : Z")]]
[[rc::args("n @ int<size_t>")]]
[[rc::returns("optional<&own<malloced<n, uninit<{ly_max_align (Z.to_nat n)}>>>, null>")]]
#endif
void *malloc(size_t n);
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
[[rc::args("&own<malloced_early<n, uninit<{ly_max_align n.toNat}>>>")]]
#else
[[rc::parameters("n : Z")]]
[[rc::args("&own<malloced_early<n, uninit<{ly_max_align (Z.to_nat n)}>>>")]]
#endif
void free(void *p);
[[rc::returns("{0} @ int<i32>")]]
int roundtrip_raw(void) { void *p=malloc(4); if(p!=(void *)0) free(p); return 0; }
