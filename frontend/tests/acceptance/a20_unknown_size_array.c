#include <refinedc.h>
// a global array of unknown size with an initialiser: the pinned desugarer sizes it; both write, identical output
int a[] = {1, 2};
int f(void) { return a[0]; }
