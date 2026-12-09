/* composed rules.
 * Contract: Preserves the input and proves distinct named arithmetic postconditions through the supplied registrations.
 * Reference: pinned RefinedC tutorial/t02_evars.c.
 */
//@rc::import composed_rules_support from feature_suite.src.extensions.composed_rules
//@rc::import composed_rules_second from feature_suite.src.extensions.composed_rules
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("{marked n}")]]
[[rc::ensures("{other (n+1)}")]]
int composed_rules(int n) { return n; }
