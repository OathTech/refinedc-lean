/* Weaken initialized memory.
 * Contract: Preserves ownership while forgetting initialized contents.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "n : Int")]]
#else
[[rc::parameters("p : loc", "n : Z")]]
#endif
[[rc::args("p @ &own<n @ int<i32>>")]]
[[rc::ensures("own p : uninit<i32>")]]
void forget_value(int *p) {}
