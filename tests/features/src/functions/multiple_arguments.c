/* Multiple refined arguments.
 * Contract: Returns the bounded mathematical sum of two distinct inputs.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("x : Int", "y : Int")]]
#else
[[rc::parameters("x : Z", "y : Z")]]
#endif
[[rc::args("x @ int<i32>", "y @ int<i32>")]]
[[rc::requires("{min_int i32 ≤ x+y}", "{x+y ≤ max_int i32}")]]
[[rc::returns("{x+y} @ int<i32>")]]
int multiple_arguments(int x, int y) { return x+y; }
