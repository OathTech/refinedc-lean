#include <refinedc.h>
#include <stddef.h>
// a string literal with an encoding prefix initialising a wchar_t array: a constraint violation of the Cerberus frontend on both sides (exit 1); the port prints the class of the violation where RefinedC prints its table entry
wchar_t w[] = L"ab";
int f(void) { return 0; }
