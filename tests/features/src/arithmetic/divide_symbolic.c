/* Division with symbolic positive denominator.
 * Contract: Returns the mathematical quotient for nonnegative numerator and positive denominator.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int", "d : Int")]]
#else
[[rc::parameters("n : Z", "d : Z")]]
#endif
[[rc::args("n @ int<i32>", "d @ int<i32>")]]
[[rc::requires("{0 ≤ n}", "{0 < d}")]]
[[rc::returns("{Z.div n d} @ int<i32>")]]
int divide_symbolic(int n,int d) { return n/d; }
