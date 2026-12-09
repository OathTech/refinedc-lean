/* early return.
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
int early_return(int n) { if (n == 0) return n; return n; }
