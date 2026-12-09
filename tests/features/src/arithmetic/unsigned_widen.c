/* Unsigned widening cast.
 * Contract: Preserves the unsigned input integer.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
#ifdef REFINEDC_LEAN
//@rc::import GroundBounds from RefinedC.LeanSupport (for proofs only)
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<u32>")]]
[[rc::returns("n @ int<u64>")]]
unsigned long unsigned_widen(unsigned int n) { return (unsigned long)n; }
