/* Copied from upstream's include/assume.h (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean back-end: the
   header include/refinedc_malloc.h includes it, and a header found only through the differential's scratch include path
   leaves that path in the printed code module's `file_0`; copied unchanged — its one annotation, `False`, is the same
   in Lean. */
#ifndef ASSUME_H
#define ASSUME_H

#include <assert.h>

// TODO: Add void op_type and let this return void instead of int
[[rc::ensures("False")]]
static inline int safe_exit() {
#if defined (__refinedc__)
  while(1){}
#else
  // TODO: Should this be something else?
  assert(0);
#endif
  return 0;
}

// TODO: use gcc statement expressions with ({ }) here?
#define assume(x) ((!x) ? safe_exit(), 0 : 0)

#endif
