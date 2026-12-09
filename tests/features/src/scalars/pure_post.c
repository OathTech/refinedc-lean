/* Pure postcondition with a return witness.
 * Contract: The result equals the input and satisfies its positive input constraint.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::requires("{0 < n}")]]
#ifdef REFINEDC_LEAN
[[rc::exists("r : Int")]]
#else
[[rc::exists("r : Z")]]
#endif
[[rc::returns("r @ int<i32>")]]
[[rc::ensures("{r = n}", "{0 < r}")]]
int pure_post(int n) { return n; }
