/* Signed widening cast.
 * Contract: Preserves the signed input integer.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
#ifdef REFINEDC_LEAN
//@rc::import GroundBounds from RefinedC.LeanSupport (for proofs only)
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::returns("n @ int<i64>")]]
long signed_widen(int n) { return (long)n; }
