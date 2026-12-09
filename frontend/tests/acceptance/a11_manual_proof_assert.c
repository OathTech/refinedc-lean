#include <refinedc.h>
// a function annotation whose argument trips loc_of_pos (the furthest read is the identifier `c` at the end): RefinedC crashes
[[rc::manual_proof("a.b:c")]]
int f(int n) { return n; }
