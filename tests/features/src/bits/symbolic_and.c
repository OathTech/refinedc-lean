/* Symbolic bitwise and.
 * Contract: Returns the bitwise conjunction of the input integers.
 * Reference: pinned RefinedC theories/typing/bitfield.v.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int", "m : Int")]]
#else
[[rc::parameters("n : Z", "m : Z")]]
#endif
[[rc::args("n @ int<u32>", "m @ int<u32>")]]
[[rc::returns("{Z.land n m} @ int<u32>")]]
unsigned int symbolic_and(unsigned int n,unsigned int m) { return n&m; }
