/* Branching recursive model and recursive calls.
 * Contract: Returns the total node count and preserves ownership of a tree of that size at the original pointer slot; no shape or termination claim.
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
[[rc::parameters("p : loc", "n : Nat")]]
#else
[[rc::parameters("p : loc", "n : nat")]]
#endif
[[rc::args("p @ &own<n @ tree_t>")]]
[[rc::requires("{n ≤ max_int i32}")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("own p : n @ tree_t")]]
int tree_count(tree_t *p) { if(*p==NULL) return 0; int l=tree_count(&(*p)->left); int r=tree_count(&(*p)->right); return l+r+1; }
