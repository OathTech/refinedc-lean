/* Flexible array member.
 * Contract: Reads the fixed header member without touching the flexible tail.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
struct flex { int length; int data[]; };
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "n : Int")]]
#else
[[rc::parameters("p : loc", "n : Z")]]
#endif
[[rc::args("p @ &own<struct<struct_flex, n @ int<i32>, uninit<{ly_with_align 0 4}>>>")]]
[[rc::returns("n @ int<i32>")]]
int flexible_array(struct flex *p) { return p->length; }
