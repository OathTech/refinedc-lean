/* Logical Iris pre/postcondition.
 * Contract: Preserves an arbitrary Iris resource while returning the exact input integer.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
#ifdef REFINEDC_LEAN
[[rc::parameters("P : {IProp GF}")]]
#else
[[rc::parameters("P : {iProp Σ}")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::requires("[P]")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("[P]")]]
int logical_frame(int n) { return n; }
