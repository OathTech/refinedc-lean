/* Narrowing within range.
 * Contract: Preserves an input known to fit in an unsigned byte.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<u32>")]]
[[rc::requires("{n ≤ 255}")]]
[[rc::returns("n @ int<u8>")]]
unsigned char narrow_bounded(unsigned int n) { return (unsigned char)n; }
