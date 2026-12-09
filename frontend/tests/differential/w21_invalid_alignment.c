// The driver's envelope-less legacy refusal of an alignment that is not a positive power of two (cerberus-lean item
// G2 at pin 1bb518576: the panic frame, exit 134, the prefix `Concrete.allocator: refused - allocation with an invalid
// alignment`); the harness's aligned_alloc hook refuses it too. Expected: NOT-COMPARABLE/driver-refusal-legacy:invalid-alignment.
#include <stdlib.h>
int main(void) {
  char *p = aligned_alloc(3, 9);
  return p != 0;
}
