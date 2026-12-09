/* Multiplication of two bounded variables.
 * Contract: Returns the exact product; both operands are between zero and ten.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int", "m : Int")]]
#else
[[rc::parameters("n : Z", "m : Z")]]
#endif
[[rc::args("n @ int<i32>", "m @ int<i32>")]]
[[rc::requires("{0 ≤ n}", "{n ≤ 10}", "{0 ≤ m}", "{m ≤ 10}")]]
[[rc::returns("{n*m} @ int<i32>")]]
int multiply_symbolic(int n,int m) { return n*m; }
