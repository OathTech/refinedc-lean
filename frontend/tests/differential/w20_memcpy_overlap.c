// The driver's envelope-less legacy refusal of an overlapping memcpy (cerberus-lean item G1 at pin 1bb518576: the
// panic frame, exit 134, the text prefix `Concrete.memcpy: refused - memcpy on overlapping objects`): the same object
// as source and destination, the suite's cheri-ci/0336-memcpy-ovelap.undef.c (RefinedC's frontend has no array
// initializer, so the object is malloc'd); the harness's memcpy hook refuses the overlap too.
// Expected: NOT-COMPARABLE/driver-refusal-legacy:memcpy-overlap.
#include <stdlib.h>
#include <string.h>
int main(void) {
  char *p = malloc(1);
  p[0] = 7;
  memcpy(p, p, 1);
  return p[0];
}
