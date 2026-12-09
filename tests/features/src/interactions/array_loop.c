/* Array traversal with preserved ownership.
 * Contract: Reads each modeled element and returns the original array unchanged; zero length is allowed.
 * Reference: pinned RefinedC tutorial/t07_arrays.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "xs : {List Int}", "n : Nat")]]
[[rc::args("p @ &own<array<i32, {xs at_type (int i32)}>>", "n @ int<i32>")]]
[[rc::requires("{n = xs.length}")]]
[[rc::ensures("own p : array<i32, {xs at_type (int i32)}>")]]
#else
[[rc::parameters("p : loc", "xs : {list Z}", "n : nat")]]
[[rc::args("p @ &own<array<i32, {xs `at_type` int i32}>>", "n @ int<i32>")]]
[[rc::requires("{n = length xs}")]]
[[rc::ensures("own p : array<i32, {xs `at_type` int i32}>")]]
#endif
void array_loop(int *p, int n) {
#ifdef REFINEDC_LEAN
[[rc::exists("i : Nat")]]
#else
[[rc::exists("i : nat")]]
#endif
[[rc::inv_vars("i : i @ int<i32>")]]
#ifdef REFINEDC_LEAN
[[rc::constraints("{i ≤ n}")]]
#else
[[rc::constraints("{(i ≤ n)%nat}")]]
#endif
for(int i=0;i<n;i++) { int value=p[i]; }
}
