#include <refinedc.h>
// the furthest read is `>` at offset 18; the `,` is never read: warning at 18
int f(int n) { int i = 0; [[rc::inv_vars("i : {i} @ int<i32>,")]] while (i < n) { i++; } return i; }
