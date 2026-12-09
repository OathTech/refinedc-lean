/* Witness inferred through an arithmetic expression.
 * Contract: Returns 32 as eight times an existential integer.
 * Reference: pinned RefinedC tutorial/t02_evars.c.
 */
#ifdef REFINEDC_LEAN
[[rc::exists("r : Int")]]
#else
[[rc::exists("r : Z")]]
#endif
[[rc::returns("{r * 8} @ int<i32>")]]
int arithmetic_witness(void) { return 32; }
