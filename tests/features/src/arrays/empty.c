/* Array ownership empty.
 * Contract: Preserves the exact contents and locations of the specified array regions.
 * Reference: pinned RefinedC theories/typing/array.v.
 */
[[rc::parameters("p : loc")]]
#ifdef REFINEDC_LEAN
[[rc::args("p @ &own<array<i32, {([] : List Int) at_type (int i32)}>>")]]
[[rc::returns("p @ &own<array<i32, {([] : List Int) at_type (int i32)}>>")]]
#else
[[rc::args("p @ &own<array<i32, {([] : list Z) `at_type` int i32}>>")]]
[[rc::returns("p @ &own<array<i32, {([] : list Z) `at_type` int i32}>>")]]
#endif
int *empty(int *p) { return p; }
