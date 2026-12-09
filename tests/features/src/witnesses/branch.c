/* Branch-dependent return witness.
 * Contract: Returns the absolute value for a bounded input, with an explicit sign relationship.
 * Reference: pinned RefinedC tutorial/t02_evars.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::requires("{min_int i32 < n}")]]
#ifdef REFINEDC_LEAN
[[rc::exists("r : Int")]]
#else
[[rc::exists("r : Z")]]
#endif
[[rc::returns("r @ int<i32>")]]
[[rc::ensures("{0 ≤ r}", "{r = n ∨ r = -n}")]]
int branch(int n) { if(n < 0) return -n; return n; }
