/* Traversal with place wand.
 * Contract: Returns length and reconstructs ownership of the original exact integer list.
 * Reference: pinned RefinedC tutorial/t03_list.c.
 */
#include "list_model.h"
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "l : {List Int}")]]
#else
[[rc::parameters("p : loc", "l : {list Z}")]]
#endif
[[rc::args("p @ &own<l @ list_t>")]]
#ifdef REFINEDC_LEAN
[[rc::requires("{l.length ≤ max_int size_t}")]]
[[rc::returns("{l.length} @ int<size_t>")]]
#else
[[rc::requires("{length l ≤ max_int size_t}")]]
[[rc::returns("{length l} @ int<size_t>")]]
#endif
[[rc::ensures("own p : l @ list_t")]]
size_t wand_place(list_t *p) {
 size_t len=0;
#ifdef REFINEDC_LEAN
[[rc::exists("q : loc", "l1 : {List Int}")]]
[[rc::inv_vars("p : q @ &own<l1 @ list_t>", "len : {l.length - l1.length} @ int<size_t>")]]
[[rc::constraints("own p : wand<{q ◁ₗ l1 @@ list_t}, l @ list_t>")]]
#else
[[rc::exists("q : loc", "l1 : {list Z}")]]
[[rc::inv_vars("p : q @ &own<l1 @ list_t>", "len : {length l - length l1} @ int<size_t>")]]
[[rc::constraints("own p : wand<{q ◁ₗ l1 @ list_t}, l @ list_t>")]]
#endif
 while(*p != NULL) { p=&(*p)->next; len+=1; }
 return len;
}
