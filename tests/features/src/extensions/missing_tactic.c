/* Side-condition tactic omitted.
 * Contract: Returns five and requires the same positive ghost witness without the supplied tactic.
 * Reference: pinned RefinedC tutorial/t02_evars.c.
 */
[[rc::returns("{5} @ int<i32>")]]
#ifdef REFINEDC_LEAN
[[rc::ensures("{∃ k : Int, 0 < k}")]]
#else
[[rc::ensures("{∃ k : Z, 0 < k}")]]
#endif
int missing_tactic(void) { return 5; }
