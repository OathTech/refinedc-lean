#include <refinedc.h>
// an identifier then blanks: the blanks are read through Input.read and normalised: warning at 0
int f(int n) { int i = 0; [[rc::inv_vars("i  ")]] while (i < n) { i++; } return i; }
