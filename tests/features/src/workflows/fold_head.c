/* Nonempty type fold and reconstruction.
 * Contract: Reads the first integer of a nonempty folded chain and reconstructs its ownership.
 * Reference: pinned RefinedC examples/queue.c.
 */
#include "fold_model.h"
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "n : Int", "tail : {List Int}")]]
[[rc::args("p @ &own<tyfold<{(n :: tail).map (fun k cont => k @@ fold_node cont)}, null>>")]]
[[rc::ensures("own p : tyfold<{(n :: tail).map (fun k cont => k @@ fold_node cont)}, null>")]]
#else
[[rc::parameters("p : loc", "n : Z", "tail : {list Z}")]]
[[rc::args("p @ &own<tyfold<{(λ k cont, k @ fold_node cont) <$> (n :: tail)}, null>>")]]
[[rc::ensures("own p : tyfold<{(λ k cont, k @ fold_node cont) <$> (n :: tail)}, null>")]]
#endif
[[rc::returns("n @ int<i32>")]]
int fold_head(fold_node_t *p) { return (*p)->value; }
