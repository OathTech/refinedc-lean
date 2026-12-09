#include <refinedc.h>
// ail_to_coq.ml: Forbidden: nested assignment (both reject, exit 1)
int f(int x, int y) { x = y = 1; return x; }
