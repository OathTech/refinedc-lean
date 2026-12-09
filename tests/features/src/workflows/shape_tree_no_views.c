/* Shape-sensitive recursive model and view rules.
 * Contract: Returns the leftmost key or fallback and preserves the complete tree shape and keys.
 * Reference: pinned RefinedC tutorial/t08_tree.c.
 */
#include <stddef.h>
#include <refinedc.h>

//@rc::import tree_no_views from feature_suite.src.workflows.shape_tree_no_views

typedef struct [[rc::refined_by("tree : Tree")]]
               [[rc::typedef("tree_t : {view tree} @ optionalO<λ (left,key,right). &own<...>>")]]
tree_node {
  [[rc::field("left @ tree_t")]]
  struct tree_node *left;
  [[rc::field("right @ tree_t")]]
  struct tree_node *right;
  [[rc::field("key @ int<i32>")]]
  int key;
} *tree_t;

#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "tree : Tree", "fallback : Int")]]
#else
[[rc::parameters("p : loc", "tree : Tree", "fallback : Z")]]
#endif
[[rc::args("p @ &own<tree @ tree_t>", "fallback @ int<i32>")]]
#ifdef REFINEDC_LEAN
[[rc::exists("result : Int")]]
#else
[[rc::exists("result : Z")]]
#endif
[[rc::returns("result @ int<i32>")]]
[[rc::ensures("{Leftmost fallback tree result}")]]
[[rc::lemmas("leftmost_empty", "leftmost_branch")]]
[[rc::ensures("own p : tree @ tree_t")]]
int shape_tree_no_views(tree_t *tree, int fallback) {
  if (*tree == NULL) return fallback;
  tree_t *left = &(*tree)->left;
  int key = (*tree)->key;
  return shape_tree_no_views(left, key);
}
