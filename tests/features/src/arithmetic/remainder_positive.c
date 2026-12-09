/* remainder positive.
 * Contract: Returns the stated mathematical operation under its range precondition.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::requires("{0 ≤ n}")]]
#ifdef REFINEDC_LEAN
[[rc::returns("{Z.modulo n 2} @ int<i32>")]]
#else
[[rc::returns("{Z.modulo n 2} @ int<i32>")]]
#endif
int remainder_positive(int n) { return n % 2; }
