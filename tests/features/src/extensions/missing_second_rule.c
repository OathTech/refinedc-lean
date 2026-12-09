/* missing second rule.
 * Contract: Preserves the input and proves distinct named arithmetic postconditions through the supplied registrations.
 * Reference: pinned RefinedC tutorial/t02_evars.c.
 */
//@rc::import missing_second_rule_support from feature_suite.src.extensions.missing_second_rule
//@rc::import missing_second_rule_second from feature_suite.src.extensions.missing_second_rule
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("{marked n}")]]
[[rc::ensures("{other (n+1)}")]]
int missing_second_rule(int n) { return n; }
