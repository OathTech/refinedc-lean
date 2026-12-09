/* Copied from upstream's tutorial/t10_loops.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean
   back-end's spec and proof files: the one hole, `{True}`, reads the same in Lean, so the text is the upstream's. The
   three loops: unannotated, `rc::block`, `rc::full_block`. */
#include <refinedc.h>

// type checking of this function should terminate
[[rc::args("int<i32>", "int<i32>", "int<i32>")]]
[[rc::ensures("{True}")]]
void loop_without_annot(int a, int b, int c) {
  int z;
  while(a == 1) {}

  [[rc::block]]
  while(b == 1) {}

  [[rc::full_block]]
  while(c == 1) {}
}
