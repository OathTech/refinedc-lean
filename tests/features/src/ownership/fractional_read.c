/* Ownership-mode-polymorphic read.
 * Contract: Reads the value and preserves the identical location, value and abstract ownership mode beta.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "n : Int")]]
#else
[[rc::parameters("p : loc", "n : Z")]]
#endif
#ifdef REFINEDC_LEAN
[[rc::parameters("beta : OwnState")]]
#else
[[rc::parameters("beta : own_state")]]
#endif
[[rc::args("p @ &frac<beta, n @ int<i32>>")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("frac beta p : n @ int<i32>")]]
int fractional_read(int *p) { return *p; }
