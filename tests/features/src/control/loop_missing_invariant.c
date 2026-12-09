/* Missing loop invariant.
 * Contract: The same zero result is requested without an explicit invariant.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::requires("{0 ≤ n}")]]
[[rc::returns("{0} @ int<i32>")]]
int loop_missing_invariant(int n) { while(n > 0) n--; return n; }
