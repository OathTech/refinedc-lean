/* Copied from upstream's tutorial/t08_tree.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean back-end's
   spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — Coq `Z`/`bool` are `Int`/`Bool`,
   `tree Z` is the side file's `tree Int`, `gset Z` the dictionary's `gset Int`, stdpp's singleton `{[k]}` is core's
   `{k}`, its difference `∖` core's `SDiff.sdiff s {k}` (the class method spelled out: the annotation grammar admits no
   backslash in a hole), `Some` is `some`, `Is_true b` (a `bool` in a proposition) is `b = true` on both sides of `b ↔
   tree_member k t`, the `@` of a Coq-term hole is the port's `@@`; the side file t08_tree_extra.lean beside this copy
   is upstream's t08_tree_extra.v in Lean (the `rc::import` below; its NOT PORTED list names the two lemmas that have no
   Lean proof here, `tree_rel_tree_max` and `tree_rel_remove`, so `sremove`'s `rc::lemmas` names a lemma the tree lacks
   and stops at the name); the `rc::tactics` holes are the author's text in Lean's tactic syntax on the port's fronts
   (`all:` is `liAllGoals`, `try` is `liTry`, `apply:`/`apply` are `liApply`, `by` adds `liAllGoals done`); stdpp's
   `set_solver` (`sinit`) is the port's counterpart and closes; `etrans; [done|]; symmetry` (`smember`) has no front
   in the port, so its upstream name stands and that proof module stops at the name; upstream's one item on `remove` is dropped, the port's
   proof having no goal left for it. The header talloc.h (its holes in Lean likewise) sits beside
   this file. The C and the annotation grammar are unchanged. */
#include <stdbool.h>
#include <refinedc.h>
#include "talloc.h"

//@rc::import t08_tree_extra from RefinedCExamples.tutorial.t08_tree

// In part inspired from the following example from Verifast:
// https://github.com/verifast/verifast/blob/master/examples/sorted_bintree.c

typedef struct [[rc::refined_by("t: {tree Int}")]]
               [[rc::typedef("tree_t : {node_data t} @ optionalO<λ (l,k,r). &own<...>>")]]
tree {
  [[rc::field("l @ tree_t")]]
  struct tree* left;

  [[rc::field("r @ tree_t")]]
  struct tree* right;

  [[rc::field("k @ int<i32>")]]
  int key;
} *tree_t;

[[rc::returns("leaf @ tree_t")]]
tree_t empty(){
  return NULL;
}

[[rc::parameters("k : Int")]]
[[rc::args("k @ int<i32>")]]
[[rc::requires("[talloc_initialized]")]]
[[rc::returns("{node leaf k leaf} @ tree_t")]]
tree_t init(int key){
  struct tree *node = talloc(sizeof(struct tree));
  node->left  = NULL;
  node->key   = key;
  node->right = NULL;
  return node;
}

[[rc::parameters("l : {tree Int}", "k : Int", "r : {tree Int}")]]
[[rc::args("l @ tree_t", "k @ int<i32>", "r @ tree_t")]]
[[rc::requires("[talloc_initialized]")]]
[[rc::returns("{node l k r} @ tree_t")]]
tree_t node(tree_t left, int key, tree_t right){
  struct tree *node = talloc(sizeof(struct tree));
  node->left  = left;
  node->key   = key;
  node->right = right;
  return node;
}

[[rc::parameters("p : loc")]]
[[rc::args("p @ &own<tree_t>")]]
[[rc::requires("[talloc_initialized]")]]
[[rc::ensures("own p : uninit<void*>")]]
void free_tree(tree_t* t){
  if(*t != NULL){
    free_tree(&((*t)->left));
    free_tree(&((*t)->right));
    tfree(sizeof(struct tree), *t);
  }
}

[[rc::parameters("p : loc", "t : {tree Int}", "k : Int")]]
[[rc::args("p @ &own<t @ tree_t>", "k @ int<i32>")]]
[[rc::exists("b : Bool")]]
[[rc::returns("b @ builtin_boolean")]]
[[rc::ensures("own p : t @ tree_t", "{b = true ↔ tree_member k t = true}")]]
bool member_rec(tree_t* t, int k){
  if(*t == NULL) return false;
  if((*t)->key == k) return true;
  if(k < (*t)->key) return member_rec(&((*t)->left), k);
  return member_rec(&((*t)->right), k);
}

[[rc::parameters("p : loc", "t : {tree Int}", "k : Int")]]
[[rc::args("p @ &own<t @ tree_t>", "k @ int<i32>")]]
[[rc::exists("b : Bool")]]
[[rc::returns("b @ builtin_boolean")]]
[[rc::ensures("own p : t @ tree_t", "{b = true ↔ tree_member k t = true}")]]
bool member(tree_t* t, int k){
  tree_t* cur = &*t;

  [[rc::exists("p_cur : loc", "branch : {tree Int}")]]
  [[rc::inv_vars("cur : p_cur @ &own<branch @ tree_t>")]]
  [[rc::inv_vars("t : p @ &own<wand<{p_cur ◁ₗ branch @@ tree_t}, t @ tree_t>>")]]
  [[rc::constraints("{tree_member k t = true ↔ tree_member k branch = true}")]]
  while(*cur != NULL){
    if((*cur)->key == k) return true;
    if(k < (*cur)->key){
      cur = &((*cur)->left);
    } else {
      cur = &((*cur)->right);
    }
  }
  return false;
}

[[rc::parameters("p : loc", "t : {tree Int}", "k : Int")]]
[[rc::args("p @ &own<t @ tree_t>", "k @ int<i32>")]]
[[rc::requires("[talloc_initialized]")]]
[[rc::ensures("own p : {tree_insert k t} @ tree_t")]]
void insert_rec(tree_t* t, int k){
  if(*t == NULL){
    *t = node(NULL, k, NULL);
  } else {
    if((*t)->key == k) return;
    if(k < (*t)->key){
      insert_rec(&((*t)->left), k);
    } else {
      insert_rec(&((*t)->right), k);
    }
  }
}

[[rc::parameters("p : loc", "t : {tree Int}", "k : Int")]]
[[rc::args("p @ &own<t @ tree_t>", "k @ int<i32>")]]
[[rc::requires("[talloc_initialized]")]]
[[rc::ensures("own p : {tree_insert k t} @ tree_t")]]
void insert(tree_t* t, int k){
  tree_t* cur = &*t;

  [[rc::exists("p_cur : loc", "branch : {tree Int}")]]
  [[rc::inv_vars("cur : p_cur @ &own<branch @ tree_t>")]]
  [[rc::inv_vars("t : p @ &own<wand<{p_cur ◁ₗ (tree_insert k branch) @@ tree_t}, {tree_insert k t} @ tree_t>>")]]
  while(*cur != NULL){
    if((*cur)->key == k) return;
    if(k < (*cur)->key){
      cur = &((*cur)->left);
    } else {
      cur = &((*cur)->right);
    }
  }

  *cur = node(NULL, k, NULL);
}

[[rc::parameters("p : loc", "l : {tree Int}", "k : Int", "r : {tree Int}")]]
[[rc::args("p @ &own<{node l k r} @ tree_t>")]]
[[rc::exists("res : Int")]]
[[rc::returns("res @ int<i32>")]]
[[rc::ensures("{tree_max (node l k r) = some res}")]]
[[rc::ensures("own p : {node l k r} @ tree_t")]]
int tree_max(tree_t* t){
    if((*t)->right == NULL) {
        return (*t)->key;
    }
    return tree_max(&((*t)->right));
}

[[rc::parameters("p : loc", "t : {tree Int}", "k : Int")]]
[[rc::args("p @ &own<t @ tree_t>", "k @ int<i32>")]]
[[rc::requires("[talloc_initialized]")]]
[[rc::ensures("own p : {tree_remove k t} @ tree_t")]]
void remove(tree_t* t, int k){
  tree_t tmp;
  int m;
  if(*t == NULL) {
    return;
  }

  if(k == (*t)->key) {
    if((*t)->left != NULL){
      m = tree_max(&(*t)->left);
      remove(&(*t)->left, m);
      (*t)->key = m;
    } else {
      tmp = (*t)->right;
      tfree(sizeof(struct tree), *t);
      *t = tmp;
    }
  } else if(k < (*t)->key){
    remove(&(*t)->left, k);
  } else {
    remove(&(*t)->right, k);
  }
}

//@rc::typedef (s : {gset Int}) @ stree_t [unfold_order(90)] := ∃ t. t @ tree_t & {tree_rel s t}

[[rc::returns("{∅} @ stree_t")]]
 [[rc::lemmas("LeafRel")]]
tree_t sempty(){
  return empty();
}

[[rc::parameters("k : Int")]]
[[rc::args("k @ int<i32>")]]
[[rc::requires("[talloc_initialized]")]]
[[rc::returns("{{k}} @ stree_t")]]
 [[rc::tactics("liAllGoals (liTry (liApply NodeRel <;> (liTry (liApply LeafRel)) <;> set_solver))")]]
tree_t sinit(int key){
  return init(key);
}

[[rc::parameters("p : loc")]]
[[rc::args("p @ &own<stree_t>")]]
[[rc::requires("[talloc_initialized]")]]
[[rc::ensures("own p : uninit<void*>")]]
void sfree_tree(tree_t* t){
  free_tree(t);
}

[[rc::parameters("p : loc", "s : {gset Int}", "k : Int")]]
[[rc::args("p @ &own<s @ stree_t>", "k @ int<i32>")]]
[[rc::exists("b : Bool")]]
[[rc::returns("b @ builtin_boolean")]]
[[rc::ensures("own p : s @ stree_t", "{b = true ↔ k ∈ s}")]]
 [[rc::tactics("liAllGoals (liTry (etrans; [done|]; symmetry; liApply tree_rel_member; liAllGoals done))")]]
bool smember(tree_t* t, int k){
  return member(t, k);
}

[[rc::parameters("p : loc", "s : {gset Int}", "k : Int")]]
[[rc::args("p @ &own<s @ stree_t>", "k @ int<i32>")]]
[[rc::requires("[talloc_initialized]")]]
[[rc::ensures("own p : {{k} ∪ s} @ stree_t")]]
 [[rc::lemmas("tree_rel_insert")]]
void sinsert(tree_t* t, int k){
  insert(t, k);
}

[[rc::parameters("p : loc", "s : {gset Int}", "k : Int")]]
[[rc::args("p @ &own<s @ stree_t>", "k @ int<i32>")]]
[[rc::requires("[talloc_initialized]")]]
[[rc::ensures("own p : {SDiff.sdiff s {k}} @ stree_t")]]
 [[rc::lemmas("tree_rel_remove")]]
void sremove(tree_t* t, int k){
  remove(t, k);
}


[[rc::requires("[talloc_initialized]")]]
[[rc::returns("{0} @ int<i32>")]]
int main(){
  tree_t t = sempty();
  t = sinit(3);

  //assert(!member(&t, 2)); // FIXME cast missing?

  sinsert(&t, 2);

  assert(smember(&t, 2));
  assert(smember(&t, 3));

  sremove(&t, 3);
  //assert(!member(t, 3); // FIXME cast missing?

  sinsert(&t, 3);
  assert(smember(&t, 2));

  sremove(&t, 3);
  //assert(!member(t, 3); // FIXME cast missing?

  sfree_tree(&t);

  return 0;
}
