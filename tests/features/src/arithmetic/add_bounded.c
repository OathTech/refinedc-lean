/* add bounded.
 * Contract: Returns the stated mathematical operation under its range precondition.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::requires("{n + 1 ≤ max_int i32}")]]
[[rc::returns("{n + 1} @ int<i32>")]]
int add_bounded(int n) { return n + 1; }
