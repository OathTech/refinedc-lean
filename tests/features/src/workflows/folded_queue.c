/* Existential tail with constrained ownership.
 * Contract: Tests nonemptiness of a folded queue while preserving the exact model and end constraint.
 * Reference: pinned RefinedC examples/queue.c.
 */
#include "queue_model.h"
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "xs : {List Int}")]]
[[rc::returns("{decide (xs ≠ [])} @ builtin_boolean")]]
#else
[[rc::parameters("p : loc", "xs : {list Z}")]]
[[rc::returns("{bool_decide (xs ≠ [])} @ builtin_boolean")]]
#endif
[[rc::args("p @ &own<xs @ queue_t>")]]
[[rc::ensures("own p : xs @ queue_t")]]
bool folded_queue(queue_t *p) { return (*p)->head != NULL; }
