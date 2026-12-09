#include <refinedc.h>
// an ambiguous argument: `T & own x : U & c` is (T & (own x : U)) & c or T & (own x : (U & c)); Earley keeps one derivation per span and RefinedC accepts, the port refuses with a finding (R1.12: the first parse is not Earley's survivor by any shared principle)
[[rc::args("int<i32> & own x : int<i32> & {True}")]]
int f(int n) { return n; }
