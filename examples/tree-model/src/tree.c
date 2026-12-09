#include <stddef.h>
#include <refinedc.h>

//@rc::import tree_model from proofs.src.tree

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

[[rc::returns("empty @ tree_t")]]
tree_t tree_empty(void) { return NULL; }

[[rc::parameters("p : loc", "left : Tree", "key : Int", "right : Tree")]]
[[rc::args("p @ &own<{branch left key right} @ tree_t>")]]
[[rc::returns("key @ int<i32>")]]
[[rc::ensures("own p : {branch left key right} @ tree_t")]]
int tree_root(tree_t *tree) { return (*tree)->key; }

[[rc::parameters("p : loc", "tree : Tree", "fallback : Int")]]
[[rc::args("p @ &own<tree @ tree_t>", "fallback @ int<i32>")]]
[[rc::exists("result : Int")]]
[[rc::returns("result @ int<i32>")]]
[[rc::ensures("{Leftmost fallback tree result}")]]
[[rc::lemmas("leftmost_empty", "leftmost_branch")]]
[[rc::ensures("own p : tree @ tree_t")]]
int tree_first(tree_t *tree, int fallback) {
  if (*tree == NULL) return fallback;
  tree_t *left = &(*tree)->left;
  int key = (*tree)->key;
  return tree_first(left, key);
}
