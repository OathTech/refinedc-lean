/* Existential inside a return type.
 * Contract: Returns an existential integer constrained to be positive.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
#ifdef REFINEDC_LEAN
[[rc::returns("∃ r : Int. r @ int<i32> & {0 < r}")]]
#else
[[rc::returns("∃ r : Z. r @ int<i32> & {0 < r}")]]
#endif
int existential_type(void) { return 5; }
