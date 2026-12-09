#include <refinedc.h>
// the furthest read is `@` at the end (Earley.string, normalised): warning at 0
int f(int n) { int i = 0; [[rc::inv_vars("i : {i} @")]] while (i < n) { i++; } return i; }
