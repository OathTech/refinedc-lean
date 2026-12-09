#include <refinedc.h>
// the empty argument: the end-of-input buffer at column 0 is the argument length 0: RefinedC crashes
int f(int n) { int i = 0; [[rc::inv_vars("")]] while (i < n) { i++; } return i; }
