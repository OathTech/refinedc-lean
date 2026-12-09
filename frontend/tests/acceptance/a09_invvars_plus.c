#include <refinedc.h>
// nothing read: warning at 0
int f(int n) { int i = 0; [[rc::inv_vars("+++")]] while (i < n) { i++; } return i; }
