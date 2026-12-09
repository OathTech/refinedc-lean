// The shared desugarer's envelope-less legacy refusal of a union initializer designating a non-first member
// (cerberus-lean at pin 1bb518576: `Desugaring_init.moveTo_aux: refused - union initializer
// designating a member other than the first`). The port runs the same desugarer, so it aborts first (exit 134, the
// PANIC line) and the program is NOT-RUN/port-abort; the driver's record carries the refusal all the same.
union u { int i; char c[4]; };
int main(void) {
  union u x = { .c = {1, 2, 3, 4} };
  return x.c[0];
}
