/* SimplBoth determines an existential witness.
 * Contract: Returns five times an inferred integer witness; omits the inversion rule.
 * Reference: pinned RefinedC tutorial/t02_evars.c.
 */
#ifdef REFINEDC_LEAN
[[rc::exists("n : Int")]]
#else
[[rc::exists("n : Z")]]
#endif
[[rc::returns("{n * 5} @ int<i32>")]]
int witness_no_rule(void) { return 20; }
