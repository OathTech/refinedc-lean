/* Copied from upstream's include/refinedc_malloc.h (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean
   back-end: the annotations' holes are rewritten in Lean syntax by hand — `Z` is `Int`, `Z.to_nat n` is `n.toNat`; the
   import names the port's module (`Malloc`, the printer's `refinedc.typing` ↦ `RefinedC.Typing` mapping keeping the
   module's spelling); the context class is the port's `MallocG`. The C and the annotation grammar are unchanged.
   */

/**
 * RefinedC support for malloc
 */
#ifndef REFINEDC_MALLOC_H
#define REFINEDC_MALLOC_H

#include <stddef.h>
#include <assume.h>

//@rc::import Malloc from refinedc.typing

//@rc::context [MallocG GF]

/** Specifications for standard library allocation and deallocation functions */
[[rc::parameters("n : Int")]]
[[rc::args("n @ int<size_t>")]]
[[rc::returns("optional<&own<malloced<n, uninit<{ly_max_align n.toNat}>>>, null>")]]
void *malloc(size_t sz);

// TODO: In theory we can weaken [ly_max_align (Z.to_nat n)] to
// [ly_with_align (Z.to_nat n) 1] since [malloc_block] guarantees the
// alignment of the location, but the automation currently does not like that
[[rc::parameters("n : Int")]]
[[rc::args("&own<malloced_early<n, uninit<{ly_max_align n.toNat}>>>")]]
void free(void *p);

/** Commonly used wrappers for malloc and free */
[[rc::parameters("n : Int")]]
[[rc::args("n @ int<size_t>")]]
[[rc::returns("&own<malloced<n, uninit<{ly_max_align n.toNat}>>>")]]
void *xmalloc(size_t sz) {
  void *p = malloc(sz);
  if(p == NULL) { safe_exit(); }
  return p;
}

#endif
