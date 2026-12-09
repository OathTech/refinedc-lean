#include <refinedc.h>
// The furthest read is an identifier ending at the end of the argument (base_ident, unnormalised): loc_of_pos falls off the pieces, RefinedC crashes
int f(int n) { int i = 0; [[rc::inv_vars("i")]] while (i < n) { i++; } return i; }
