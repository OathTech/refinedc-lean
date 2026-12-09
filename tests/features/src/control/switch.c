/* switch.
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
int switch_case(int n) { switch (n) { case 0: return 0; case 1: return 1; default: return n; } }
