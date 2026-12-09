/* Annotated continue loop.
 * Contract: If it returns, returns zero from a nonnegative countdown; no termination claim.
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
int loop_continue(int n) {
#ifdef REFINEDC_LEAN
[[rc::exists("k : Int")]]
#else
[[rc::exists("k : Z")]]
#endif
[[rc::inv_vars("n : k @ int<i32>")]]
[[rc::constraints("{0 ≤ k}")]]
while(n > 0) { n--; if(n >= 0) continue; return 99; }
return n;
}
