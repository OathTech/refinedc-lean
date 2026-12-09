/* Allocation and deallocation composition.
 * Contract: Returns seven after freeing a successfully allocated object, or zero on allocation failure.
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
#ifdef REFINEDC_LEAN
[[rc::exists("r : Int")]]
#else
[[rc::exists("r : Z")]]
#endif
[[rc::returns("r @ int<i32>")]]
[[rc::ensures("{r = 0 ∨ r = 7}")]]
int allocate_free(void) { int *p=malloc(sizeof(int)); if(p==NULL) return 0; *p=7; int n=*p; free(p); return n; }
