// The driver's typed kill UPSTREAM_CRASH (a `ModelFailure` record carrying the envelope, exit 1): memcmp over
// uninitialised bytes reaches CerbMem.memcmp's mirrored `assert false` (impl_mem.ml:2658-2659, an upstream Cerberus
// crash); the harness's memcmp hook meets the poison bytes. Expected: UPSTREAM-CRASH/<site>:<stepper class>.
#include <string.h>
int main(void) {
  char a[4];
  char b[4];
  return memcmp(a, b, 4) == 0;
}
