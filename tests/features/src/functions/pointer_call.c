/* Function pointer call.
 * Contract: Calls a verified identity function indirectly and returns seven.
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
int pointer_call(void) { int (*f)(int)=callee; return f(7); }
