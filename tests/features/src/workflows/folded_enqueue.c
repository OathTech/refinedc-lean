/* Tail-slot mutation using tyfold and own_constrained, from examples/queue.c.
 * The caller supplies the owned node; allocation is a separate feature.
 * Contract: appends exactly the supplied integer and transfers its ownership.
 */
#include "queue_model.h"
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "xs : {List Int}", "n : Int")]]
#else
[[rc::parameters("p : loc", "xs : {list Z}", "n : Z")]]
#endif
[[rc::args("p @ &own<xs @ queue_t>", "n @ fold_node<null>")]]
[[rc::ensures("own p : {xs ++ [n]} @ queue_t")]]
void folded_enqueue(queue_t *p, fold_node_t node) {
 *(*p)->tail=node;
 (*p)->tail=&node->next;
}
