/* Unary ~ and - on a _Bool operand.
 * Contract: Returns exactly -2 or -1 for ~b and -1 or 0 for -b; the operand is promoted to int and is 0 or 1.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml and theories/typing/boolean.v.
 */
#ifdef REFINEDC_LEAN
//@rc::import BoolArith from RefinedC.LeanSupport (for proofs only)
[[rc::parameters("b : Bool")]]
#else
[[rc::parameters("b : bool")]]
#endif
[[rc::args("b @ builtin_boolean")]]
[[rc::returns("{if b then -2 else -1} @ int<i32>")]]
#ifdef REFINEDC_LEAN
[[rc::tactics("liAllGoals (liTry (cases b <;> decide))")]]
#else
[[rc::tactics("all: try by destruct b.")]]
#endif
int bool_not(_Bool b) { return ~b; }

#ifdef REFINEDC_LEAN
[[rc::parameters("b : Bool")]]
#else
[[rc::parameters("b : bool")]]
#endif
[[rc::args("b @ builtin_boolean")]]
[[rc::returns("{if b then -1 else 0} @ int<i32>")]]
#ifdef REFINEDC_LEAN
[[rc::tactics("liAllGoals (liTry (cases b <;> decide))")]]
#else
[[rc::tactics("all: try by destruct b.")]]
#endif
int bool_neg(_Bool b) { return -b; }
