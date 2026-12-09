/* Allocator contract and allocation failure.
 * Contract: Returns null or an allocated integer initialized to seven; conditional on malloc contract.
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
[[rc::returns("optional<&own<malloced<{4}, {7} @ int<i32>>>, null>")]]
int *failure_branch(void) { int *p=malloc(sizeof(int)); if(p==NULL) return NULL; *p=7; return p; }
