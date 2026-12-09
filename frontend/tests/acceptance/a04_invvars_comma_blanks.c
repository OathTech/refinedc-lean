#include <refinedc.h>
// as a03 with trailing blanks
int f(int n) { int i = 0; [[rc::inv_vars("i : {i} @ int<i32>,  ")]] while (i < n) { i++; } return i; }
