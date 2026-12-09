/* Unary ~ on a _Bool operand, computed without the promotion.
 * Contract: Deliberately claims 254 or 255, the complement at the operand's own eight-bit type.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml and theories/typing/boolean.v.
 */
#ifdef REFINEDC_LEAN
//@rc::import BoolArith from RefinedC.LeanSupport (for proofs only)
[[rc::parameters("b : Bool")]]
#else
[[rc::parameters("b : bool")]]
#endif
[[rc::args("b @ builtin_boolean")]]
[[rc::returns("{if b then 254 else 255} @ int<i32>")]]
#ifdef REFINEDC_LEAN
[[rc::tactics("liAllGoals (liTry (cases b <;> decide))")]]
#else
[[rc::tactics("all: try by destruct b.")]]
#endif
int bool_unary_narrow(_Bool b) { return ~b; }
