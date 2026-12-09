#ifndef FEATURE_QUEUE_MODEL_H
#define FEATURE_QUEUE_MODEL_H
#include "fold_model.h"
#include <stdbool.h>
#ifdef REFINEDC_LEAN
typedef struct [[rc::refined_by("xs : {List Int}")]]
#else
typedef struct [[rc::refined_by("xs : {list Z}")]]
#endif
[[rc::typedef("queue_t : ∃ end_slot. own_constrained<tyown_constraint<end_slot, null>, &own<...>>")]] queue {
#ifdef REFINEDC_LEAN
[[rc::field("tyfold<{xs.map (fun k cont => k @@ fold_node cont)}, place<end_slot>>")]]
#else
[[rc::field("tyfold<{(λ k cont, k @ fold_node cont) <$> xs}, place<end_slot>>")]]
#endif
fold_node_t head;
[[rc::field("&own<place<end_slot>>")]] fold_node_t *tail;
} *queue_t;
#endif
