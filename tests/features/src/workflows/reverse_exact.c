/* Exact-content list reversal.
 * Contract: Returns the exact reversed list, not only its length.
 * Reference: pinned RefinedC tutorial/t03_list.c.
 */
#include "list_model.h"
#ifdef REFINEDC_LEAN
//@rc::import List from RefinedC.LeanSupport (for proofs only)
[[rc::parameters("l : {List Int}")]]
[[rc::returns("{l.reverse} @ list_t")]]
#else
[[rc::parameters("l : {list Z}")]]
[[rc::returns("{rev l} @ list_t")]]
#endif
[[rc::args("l @ list_t")]]
list_t reverse_exact(list_t p) {
 list_t w=NULL;
#ifdef REFINEDC_LEAN
[[rc::exists("l1 : {List Int}", "l2 : {List Int}")]]
[[rc::constraints("{l = l1.reverse ++ l2}")]]
#else
[[rc::exists("l1 : {list Z}", "l2 : {list Z}")]]
[[rc::constraints("{l = rev l1 ++ l2}")]]
#endif
[[rc::inv_vars("w : l1 @ list_t", "p : l2 @ list_t")]]
 while(p != NULL) { list_t t=p->next; p->next=w; w=p; p=t; }
 return w;
}
