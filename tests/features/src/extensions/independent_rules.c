/* independent rules.
 * Contract: Preserves the input and proves distinct named arithmetic postconditions through the supplied registrations.
 * Reference: pinned RefinedC tutorial/t02_evars.c.
 */
//@rc::import independent_rules_support from feature_suite.src.extensions.independent_rules
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("{marked n}")]]
int independent_rules(int n) { return n; }
