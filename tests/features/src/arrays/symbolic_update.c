/* Symbolic update preserving other elements.
 * Contract: Returns ownership of the original array with only index i replaced by seven.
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
#ifdef REFINEDC_LEAN
[[rc::ensures("own p : array<i32, {(<[i := 7]> xs) at_type (int i32)}>")]]
#else
[[rc::ensures("own p : array<i32, {(<[i:=7]> xs) `at_type` int i32}>")]]
#endif
void symbolic_update(int *p, int i) { p[i]=7; }
