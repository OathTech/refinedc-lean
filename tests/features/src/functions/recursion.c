/* Recursive countdown.
 * Contract: Returns zero under a nonnegative input precondition; termination is not claimed.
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
int recursion(int n) { if(n==0) return 0; return recursion(n-1); }
