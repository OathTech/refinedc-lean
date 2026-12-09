/* Proposition-indexed optional pointer.
 * Contract: Returns whether the proposition-indexed optional shared pointer is null.
 * Reference: pinned RefinedC examples/tests.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("{n = 0} @ optional<&shr<{7} @ int<i32>>, null>")]]
#ifdef REFINEDC_LEAN
[[rc::returns("{decide (n ≠ 0)} @ builtin_boolean")]]
#else
[[rc::returns("{bool_decide (n ≠ 0)} @ builtin_boolean")]]
#endif
_Bool optional(int *p) { return p == (void *)0; }
