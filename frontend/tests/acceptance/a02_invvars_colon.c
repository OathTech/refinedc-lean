#include <refinedc.h>
// the furthest read is `:` (Earley.string, normalised to the next line, column 0): a warning, the annotation ignored
int f(int n) { int i = 0; [[rc::inv_vars("i :")]] while (i < n) { i++; } return i; }
