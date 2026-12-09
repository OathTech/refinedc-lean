/* Empty branching recursive type.
 * Contract: Returns the empty tree with zero nodes.
 * Reference: pinned RefinedC tutorial/t08_tree.c.
 */
#include <stddef.h>
#ifdef REFINEDC_LEAN
typedef struct [[rc::refined_by("n : Nat")]]
[[rc::exists("l : Nat", "r : Nat")]]
#else
typedef struct [[rc::refined_by("n : nat")]]
[[rc::exists("l : nat", "r : nat")]]
#endif
[[rc::typedef("tree_t : {0 < n} @ optional<&own<...>, null>")]]
#ifdef REFINEDC_LEAN
[[rc::constraints("{n = l + r + 1}")]]
#else
[[rc::constraints("{n = (l + r + 1)%nat}")]]
#endif
node {
[[rc::field("l @ tree_t")]]
struct node *left;
[[rc::field("r @ tree_t")]]
struct node *right;
} *tree_t;
#ifdef REFINEDC_LEAN
[[rc::returns("{0} @ tree_t")]]
#else
[[rc::returns("{0%nat} @ tree_t")]]
#endif
tree_t tree_empty(void) { return NULL; }
