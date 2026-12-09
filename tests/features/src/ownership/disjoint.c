/* Disjoint owned arguments.
 * Contract: Updating the first location preserves the second location and its value.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "q : loc", "n : Int")]]
#else
[[rc::parameters("p : loc", "q : loc", "n : Z")]]
#endif
[[rc::args("p @ &own<int<i32>>", "q @ &own<n @ int<i32>>")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("own p : {7} @ int<i32>", "own q : n @ int<i32>")]]
int disjoint(int *p, int *q) { *p = 7; return *q; }
