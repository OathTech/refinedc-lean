/* multiply constant.
 * Contract: Returns the stated mathematical operation under its range precondition.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::requires("{0 ≤ n ∧ n * 2 ≤ max_int i32}")]]
[[rc::returns("{n * 2} @ int<i32>")]]
int multiply_constant(int n) { return n * 2; }
