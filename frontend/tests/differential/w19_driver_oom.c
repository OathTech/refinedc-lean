/* the driver's allocator fails on a request sized from an address near the top of its address space (its OOM);
   the stepper's addresses start at 1, so the same request is small and succeeds (the suite's
   minimal/112-allocator-exhausted-single-request.c) */
#include <stdlib.h>
#include <stdint.h>
int main(void) {
  uintptr_t a; char *p; char *q;
  q = malloc(1);
  if (q == NULL) return 3;
  a = (uintptr_t)q;
  p = malloc((size_t)(a - 7));
  if (p == NULL) return 4;
  return (int)((uintptr_t)p & 0xff);
}
