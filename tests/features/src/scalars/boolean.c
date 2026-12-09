/* C Boolean with propositional refinement.
 * Contract: Returns the truth value of equality to zero.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
#ifdef REFINEDC_LEAN
[[rc::returns("{decide (n = 0)} @ builtin_boolean")]]
#else
[[rc::returns("{bool_decide (n = 0)} @ builtin_boolean")]]
#endif
_Bool boolean(int n) { return n == 0; }
