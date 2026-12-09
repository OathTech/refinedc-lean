/* shared read.
 * Contract: Reads the original value and returns the same location, contents and ownership mode.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "n : Int")]]
#else
[[rc::parameters("p : loc", "n : Z")]]
#endif
[[rc::args("p @ &shr<n @ int<i32>>")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("shr p : n @ int<i32>")]]
int shared_read(int *p) { return *p; }
