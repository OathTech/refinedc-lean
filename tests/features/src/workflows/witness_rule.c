/* SimplBoth determines an existential witness.
 * Contract: Returns five times an inferred integer witness; supplies the inversion rule.
 * Reference: pinned RefinedC tutorial/t02_evars.c.
 */
//@rc::import witness_rule_support from feature_suite.src.workflows.witness_rule
#ifdef REFINEDC_LEAN
[[rc::exists("n : Int")]]
#else
[[rc::exists("n : Z")]]
#endif
[[rc::returns("{n * 5} @ int<i32>")]]
int witness_rule(void) { return 20; }
