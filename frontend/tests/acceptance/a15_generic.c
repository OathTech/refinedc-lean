#include <refinedc.h>
// a generic selection: the port rejects at translate_expr (Not implemented: expr generic, F3); RefinedC's older Cerberus rejects it at parse time (feature not yet supported) — the same verdict, a different text
int f(int x) { return _Generic(x, int: 1, default: 0); }
