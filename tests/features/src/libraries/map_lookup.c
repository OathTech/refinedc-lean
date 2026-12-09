/* Finite-map insertion lookup.
 * Contract: Returns an input value as the value at its key after a model map update.
 * Reference: pinned RefinedC examples/mutable_map.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("m : {gmap Int Int}", "k : Int", "n : Int")]]
[[rc::args("n @ int<i32>")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("{(<[k := n]> m) !! k = some n}")]]
#else
[[rc::parameters("m : {gmap Z Z}", "k : Z", "n : Z")]]
[[rc::args("n @ int<i32>")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("{(<[k:=n]> m) !! k = Some n}")]]
#endif
int map_lookup(int n) { return n; }
