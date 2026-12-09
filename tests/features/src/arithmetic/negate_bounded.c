/* negate bounded.
 * Contract: Returns the stated mathematical operation under its range precondition.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::requires("{min_int i32 < n}")]]
[[rc::returns("{-n} @ int<i32>")]]
int negate_bounded(int n) { return -n; }
