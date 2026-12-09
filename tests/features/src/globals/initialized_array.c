/* Initialized global array.
 * Contract: Reads the second element under the explicit initial global ownership contract; initialization adequacy is separate.
 * Reference: pinned RefinedC tutorial/t05_main.c.
 */
#ifdef REFINEDC_LEAN
[[rc::global("array<i32, {([3,4] : List Int) at_type (int i32)}>")]]
#else
[[rc::global("array<i32, {([3;4] : list Z) `at_type` int i32}>")]]
#endif
int values[2]={3,4};
#ifdef REFINEDC_LEAN
[[rc::requires("global values : array<i32, {([3,4] : List Int) at_type (int i32)}>")]]
[[rc::ensures("global values : array<i32, {([3,4] : List Int) at_type (int i32)}>")]]
#else
[[rc::requires("global values : array<i32, {([3;4] : list Z) `at_type` int i32}>")]]
[[rc::ensures("global values : array<i32, {([3;4] : list Z) `at_type` int i32}>")]]
#endif
[[rc::returns("{4} @ int<i32>")]]
int initialized_array(void) { return values[1]; }
