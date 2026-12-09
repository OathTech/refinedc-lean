#include <refinedc.h>
// Char signedness: the desugarer evaluates the case labels under its own implementation —
// RefinedC (HafniumImpl, char unsigned) prints 255 and 128, the port (cerberus-lean DefaultImpl, char signed) -1 and -128
int k(int c) { switch (c) { case '\377': return 1; case '\200': return 2; default: return 0; } }
