/* Shared aliases.
 * Contract: Both pointer arguments name the same shared location and return its value.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "n : Int")]]
#else
[[rc::parameters("p : loc", "n : Z")]]
#endif
[[rc::args("p @ &shr<n @ int<i32>>", "p @ &shr<n @ int<i32>>")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("shr p : n @ int<i32>")]]
int shared_alias(int *p, int *q) { int n=*p; return *q; }
