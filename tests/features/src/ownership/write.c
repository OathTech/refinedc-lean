/* Owned pointer update.
 * Contract: Returns ownership of the original location containing seven.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "n : Int")]]
#else
[[rc::parameters("p : loc", "n : Z")]]
#endif
[[rc::args("p @ &own<n @ int<i32>>")]]
[[rc::ensures("own p : {7} @ int<i32>")]]
void write(int *p) { *p = 7; }
