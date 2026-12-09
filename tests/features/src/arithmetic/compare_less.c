/* Symbolic less comparison.
 * Contract: Returns the exact truth value of the mathematical comparison.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int", "m : Int")]]
#else
[[rc::parameters("n : Z", "m : Z")]]
#endif
[[rc::args("n @ int<i32>", "m @ int<i32>")]]
#ifdef REFINEDC_LEAN
[[rc::returns("{decide (n < m)} @ builtin_boolean")]]
#else
[[rc::returns("{bool_decide (n < m)} @ builtin_boolean")]]
#endif
_Bool compare_less(int n,int m) { return n < m; }
