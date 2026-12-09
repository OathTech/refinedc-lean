/* Copied from upstream's examples/latch.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean back-end (the
   source the tutorial's calls chapter depends on; its specifications are include/latch.h's). The text is upstream's. */
#include <stdbool.h>
#include <latch.h>

void latch_wait(struct latch* latch) {
  while(atomic_load(&latch->released) == (_Bool)false) {}
}

void latch_release(struct latch* latch) {
  atomic_store(&latch->released, true);
}
