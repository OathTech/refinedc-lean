/* Array ownership reassemble.
 * Contract: Preserves the exact contents and locations of the specified array regions.
 * Reference: pinned RefinedC theories/typing/array.v.
 */
[[rc::parameters("p : loc")]]
#ifdef REFINEDC_LEAN
[[rc::args("p @ &own<array<i32, {([3] : List Int) at_type (int i32)}>>", "{p +ₗ 4} @ &own<array<i32, {([4] : List Int) at_type (int i32)}>>")]]
[[rc::returns("p @ &own<array<i32, {([3,4] : List Int) at_type (int i32)}>>")]]
#else
[[rc::args("p @ &own<array<i32, {([3] : list Z) `at_type` int i32}>>", "{p +ₗ 4} @ &own<array<i32, {([4] : list Z) `at_type` int i32}>>")]]
[[rc::returns("p @ &own<array<i32, {([3;4] : list Z) `at_type` int i32}>>")]]
#endif
int *reassemble(int *p, int *q) { return p; }
