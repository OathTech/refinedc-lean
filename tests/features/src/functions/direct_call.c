/* Direct verified call.
 * Contract: Returns seven using a separately verified identity body.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::returns("n @ int<i32>")]]
int callee(int n) { return n; }
[[rc::returns("{7} @ int<i32>")]]
int direct_call(void) { return callee(7); }
