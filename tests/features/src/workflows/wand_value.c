/* Traversal with value wand.
 * Contract: Returns length and reconstructs ownership of the original exact integer list.
 * Reference: pinned RefinedC tutorial/t03_list.c.
 */
#include "list_model.h"
#ifdef REFINEDC_LEAN
[[rc::parameters("v : val", "l : {List Int}")]]
#else
[[rc::parameters("v : val", "l : {list Z}")]]
#endif
[[rc::args("at_value<v, l @ list_t>")]]
#ifdef REFINEDC_LEAN
[[rc::requires("{l.length ≤ max_int size_t}")]]
[[rc::returns("{l.length} @ int<size_t>")]]
#else
[[rc::requires("{length l ≤ max_int size_t}")]]
[[rc::returns("{length l} @ int<size_t>")]]
#endif
[[rc::ensures("v : l @ list_t")]]
size_t wand_value(list_t p) {
 size_t len=0;
#ifdef REFINEDC_LEAN
[[rc::exists("v2 : val", "l1 : {List Int}")]]
[[rc::inv_vars("p : at_value<v2, l1 @ list_t>", "len : {l.length - l1.length} @ int<size_t>")]]
[[rc::constraints("v : wand_val<void*, {v2 ◁ᵥ l1 @@ list_t}, l @ list_t>")]]
#else
[[rc::exists("v2 : val", "l1 : {list Z}")]]
[[rc::inv_vars("p : at_value<v2, l1 @ list_t>", "len : {length l - length l1} @ int<size_t>")]]
[[rc::constraints("v : wand_val<void*, {v2 ◁ᵥ l1 @ list_t}, l @ list_t>")]]
#endif
 while(p != NULL) { p=p->next; len+=1; }
 return len;
}
