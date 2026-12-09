/* switch fallthrough.
 * Contract: Preserves the input refinement through the control-flow construct.
 * Reference: pinned RefinedC tutorial/t09_switch.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
#ifdef REFINEDC_LEAN
[[rc::returns("{if n = 1 then 0 else n} @ int<i32>")]]
#else
[[rc::returns("{if bool_decide (n = 1) then 0 else n} @ int<i32>")]]
#endif
int switch_fallthrough(int n) { int m = n; switch (n) { case 0: m++; case 1: m--; break; default: break; } return m; }
