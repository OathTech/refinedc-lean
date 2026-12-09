/* Symbolic array index.
 * Contract: Reads the specified element and returns the complete original array.
 * Reference: pinned RefinedC tutorial/t07_arrays.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "xs : {List Int}", "i : Nat", "n : Int")]]
#else
[[rc::parameters("p : loc", "xs : {list Z}", "i : nat", "n : Z")]]
#endif
#ifdef REFINEDC_LEAN
[[rc::args("p @ &own<array<i32, {xs at_type (int i32)}>>", "i @ int<i32>")]]
#else
[[rc::args("p @ &own<array<i32, {xs `at_type` int i32}>>", "i @ int<i32>")]]
#endif
#ifdef REFINEDC_LEAN
[[rc::requires("{xs[i]? = some n}")]]
#else
[[rc::requires("{xs !! i = Some n}")]]
#endif
[[rc::returns("n @ int<i32>")]]
#ifdef REFINEDC_LEAN
[[rc::ensures("own p : array<i32, {xs at_type (int i32)}>")]]
#else
[[rc::ensures("own p : array<i32, {xs `at_type` int i32}>")]]
#endif
int symbolic_read(int *p, int i) { return p[i]; }
