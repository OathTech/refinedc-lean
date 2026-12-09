/* Zeroed region to integer.
 * Contract: Reads zero from an owned zero-filled integer-sized region and retains the zero value.
 * Reference: pinned RefinedC theories/typing/bytes.v.
 */
[[rc::parameters("p : loc")]]
[[rc::args("p @ &own<zeroed<i32>>")]]
[[rc::returns("{0} @ int<i32>")]]
[[rc::ensures("own p : {0} @ int<i32>")]]
int zeroed_read(int *p) { return *p; }
