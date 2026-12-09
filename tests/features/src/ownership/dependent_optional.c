/* Dependent optional pointer.
 * Contract: Reads the payload when present and returns zero for the absent case.
 * Reference: pinned RefinedC examples/tests.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("o : {Option Int}")]]
[[rc::args("o @ optionalO<λ x. &shr<x @ int<i32>>, null>")]]
[[rc::returns("{o.getD 0} @ int<i32>")]]
#else
[[rc::parameters("o : {option Z}")]]
[[rc::args("o @ optionalO<λ x. &shr<x @ int<i32>>, null>")]]
[[rc::returns("{default 0 o} @ int<i32>")]]
#endif
int dependent_optional(int *p) { if(p == (void *)0) return 0; return *p; }
