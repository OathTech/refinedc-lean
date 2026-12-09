#include <refinedc.h>
// a plain accepted program with a specification: byte-identical output
[[rc::args("{n} @ int<i32>")]]
[[rc::returns("{n} @ int<i32>")]]
int f(int n) { return n; }
