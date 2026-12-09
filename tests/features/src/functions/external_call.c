/* External function contract.
 * Contract: Returns seven conditional on the declared external identity specification.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::returns("n @ int<i32>")]]
int callee(int n) ;
[[rc::returns("{7} @ int<i32>")]]
int external_call(void) { return callee(7); }
