/* Explicit side-condition tactic.
 * Contract: Returns five and supplies a positive ghost witness through the documented tactic extension.
 * Reference: pinned RefinedC tutorial/t02_evars.c.
 */
[[rc::returns("{5} @ int<i32>")]]
#ifdef REFINEDC_LEAN
[[rc::ensures("{∃ k : Int, 0 < k}")]]
[[rc::tactics("liAllGoals (liTry (liExists 1; liOmega))")]]
#else
[[rc::ensures("{∃ k : Z, 0 < k}")]]
[[rc::tactics("all: try by exists 1; lia.")]]
#endif
int explicit_tactic(void) { return 5; }
