/* Symbolic greater_equal comparison.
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
[[rc::returns("{decide (m ≤ n)} @ builtin_boolean")]]
#else
[[rc::returns("{bool_decide (m ≤ n)} @ builtin_boolean")]]
#endif
_Bool compare_greater_equal(int n,int m) { return n >= m; }
