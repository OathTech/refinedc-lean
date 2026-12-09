#include <refinedc.h>
// a valid loop annotation: accepted on both sides, byte-identical output
int f(int n) { int i = 0; [[rc::inv_vars("i : {i} @ int<i32>")]] while (i < n) { i++; } return i; }
