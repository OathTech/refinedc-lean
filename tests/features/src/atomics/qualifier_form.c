/* Atomic qualifier spelling.
 * Contract: Checks _Atomic int rather than the atomic_int typedef; both are valid C atomic types.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
#include <stdatomic.h>
[[rc::returns("{7} @ int<i32>")]]
int qualifier_form(void) { _Atomic int n=7; return atomic_load(&n); }
