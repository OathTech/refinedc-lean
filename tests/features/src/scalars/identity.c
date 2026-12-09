/* An abstract input refinement is preserved. Reference: tutorial/t01_basic.c. */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::returns("n @ int<i32>")]]
int identity(int n) { return n; }
