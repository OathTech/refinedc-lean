/* Copied from upstream's examples/container_of.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean
   back-end's spec and proof files: the text is upstream's. The C and the annotation grammar are unchanged.
   */

#define container_of(ptr, type, member) (type *)( (unsigned char *)(ptr) - offsetof(type,member) )

struct test {
  int a;
  int b;
};

[[rc::returns("{4} @ int<i32>")]]
int container_of_test() {
  struct test t = {.a = 1, .b = 2};
  int *b = &t.b;
  *b = 3;
  struct test *pt = container_of(b, struct test, b);
  pt->a = 4;
  return t.a;
}
