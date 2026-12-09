#include <refinedc.h>
// the furthest read is `>` at 12, blanks skipped to 13: warning at 13
int f(int n) { int i = 0; [[rc::inv_vars("i : int<i32> @")]] while (i < n) { i++; } return i; }
