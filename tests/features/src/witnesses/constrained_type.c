/* Constrained input type.
 * Contract: Preserves a positive input and its positivity constraint.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32> & {0 < n}")]]
[[rc::returns("n @ int<i32> & {0 < n}")]]
int constrained_type(int n) { return n; }
