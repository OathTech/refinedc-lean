/* Exact return refinement. Reference: tutorial/t00_intro.c. */
[[rc::returns("{5} @ int<i32>")]]
int constant(void) { return 5; }
