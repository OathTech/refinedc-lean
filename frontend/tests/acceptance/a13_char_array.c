#include <refinedc.h>
// A local array whose size is a character constant: RefinedC prints mk_array_layout (it_layout i32) 2, the port 1
int f(void) { int a['\377' > 0 ? 2 : 1]; a[0] = 0; return a[0]; }
