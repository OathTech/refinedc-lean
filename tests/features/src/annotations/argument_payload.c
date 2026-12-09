/* Annotation payload on a call argument.
 * Contract: Preserves seven through a call whose first argument carries ReduceAnnot.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
#include <refinedc.h>
[[rc::args("{7} @ int<i32>")]]
[[rc::returns("{7} @ int<i32>")]]
[[rc::annot_args("0 : 0 {ReduceAnnot}")]]
int identity(int n) { return n; }
[[rc::returns("{7} @ int<i32>")]]
int argument_payload(void) { return identity(7); }
