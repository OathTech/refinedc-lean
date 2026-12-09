#include <refinedc.h>
// a bit-field: rejected by the Cerberus desugarer on both sides (Frontend error)
struct bf { unsigned a : 3; };
int f(struct bf *p) { return 0; }
