/* Return-directed existential.
 * Contract: Returns a positive existential integer, determined by the actual result.
 * Reference: pinned RefinedC tutorial/t02_evars.c.
 */
#ifdef REFINEDC_LEAN
[[rc::exists("r : Int")]]
#else
[[rc::exists("r : Z")]]
#endif
[[rc::returns("r @ int<i32>")]]
[[rc::ensures("{0 < r}")]]
int return_value(void) { return 5; }
