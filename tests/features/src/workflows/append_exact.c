/* Wand-based exact list append.
 * Contract: Transfers the second list into the first and preserves their exact concatenation.
 * Reference: pinned RefinedC tutorial/t03_list.c.
 */
#include "list_model.h"
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "l1 : {List Int}", "l2 : {List Int}")]]
#else
[[rc::parameters("p : loc", "l1 : {list Z}", "l2 : {list Z}")]]
#endif
[[rc::args("p @ &own<l1 @ list_t>", "l2 @ list_t")]]
[[rc::ensures("own p : {l1 ++ l2} @ list_t")]]
void append_exact(list_t *first, list_t second) {
 list_t *end=first;
#ifdef REFINEDC_LEAN
[[rc::exists("pl : loc", "suffix : {List Int}")]]
[[rc::inv_vars("end : pl @ &own<suffix @ list_t>")]]
[[rc::inv_vars("first : p @ &own<wand<{pl ◁ₗ (suffix ++ l2) @@ list_t}, {l1 ++ l2} @ list_t>>")]]
#else
[[rc::exists("pl : loc", "suffix : {list Z}")]]
[[rc::inv_vars("end : pl @ &own<suffix @ list_t>")]]
[[rc::inv_vars("first : p @ &own<wand<{pl ◁ₗ (suffix ++ l2) @ list_t}, {l1 ++ l2} @ list_t>>")]]
#endif
 while(*end != NULL) { end=&(*end)->next; }
 *end=second;
}
