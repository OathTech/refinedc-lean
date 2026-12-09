/* if else.
 * Contract: Preserves the input refinement through the control-flow construct.
 * Reference: pinned RefinedC tutorial/t09_switch.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::returns("n @ int<i32>")]]
int if_else(int n) { if (n == 0) return 0; else return n; }
