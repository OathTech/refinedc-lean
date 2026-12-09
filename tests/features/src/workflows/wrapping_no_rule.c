/* Custom macro typing for wrapping addition.
 * Contract: Returns the unsigned sum modulo its type modulus; omits the typing rule.
 * Reference: pinned RefinedC examples/wrapping_add.c.
 */
#include <refinedc.h>
#define WRAPPING_ADD(a,b) RC_MACRO(WrappingAdd, (a)+(b), RC_MACRO_ARG(u32), RC_MACRO_ARG(u32), RC_MACRO_EXPR(a), RC_MACRO_EXPR(b))
//@rc::import wrapping_no_rule_def from feature_suite.src.workflows.wrapping_no_rule (for code only)
#ifdef REFINEDC_LEAN
[[rc::parameters("a : Int", "b : Int")]]
[[rc::returns("{Z.modulo (a+b) (int_modulus u32)} @ int<u32>")]]
#else
[[rc::parameters("a : Z", "b : Z")]]
[[rc::returns("{(a+b) `mod` int_modulus u32} @ int<u32>")]]
#endif
[[rc::args("a @ int<u32>", "b @ int<u32>")]]
unsigned int wrapping_no_rule(unsigned int a, unsigned int b) { return WRAPPING_ADD(a,b); }
