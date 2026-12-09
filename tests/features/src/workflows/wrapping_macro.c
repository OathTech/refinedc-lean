/* Custom macro typing for wrapping addition.
 * Contract: Returns the unsigned sum modulo its type modulus; imports the existing proved typing rule.
 * Reference: pinned RefinedC examples/wrapping_add.c.
 */
#include <refinedc.h>
#define WRAPPING_ADD(a,b) RC_MACRO(WrappingAdd, (a)+(b), RC_MACRO_ARG(u32), RC_MACRO_ARG(u32), RC_MACRO_EXPR(a), RC_MACRO_EXPR(b))
//@rc::import wrapping_def from feature_suite.src.workflows.wrapping_macro (for code only)
//@rc::import wrapping_rules from feature_suite.src.workflows.wrapping_macro
#ifdef REFINEDC_LEAN
[[rc::parameters("a : Int", "b : Int")]]
[[rc::returns("{Z.modulo (a+b) (int_modulus u32)} @ int<u32>")]]
#else
[[rc::parameters("a : Z", "b : Z")]]
[[rc::returns("{(a+b) `mod` int_modulus u32} @ int<u32>")]]
#endif
[[rc::args("a @ int<u32>", "b @ int<u32>")]]
unsigned int wrapping_macro(unsigned int a, unsigned int b) { return WRAPPING_ADD(a,b); }
