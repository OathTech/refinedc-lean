/* Underdetermined postcondition witness.
 * Contract: Requires a positive ghost integer unrelated to a returned value.
 * Reference: pinned RefinedC tutorial/t02_evars.c.
 */
#ifdef REFINEDC_LEAN
[[rc::exists("r : Int")]]
#else
[[rc::exists("r : Z")]]
#endif
[[rc::ensures("{0 < r}")]]
void underdetermined(void) {}
