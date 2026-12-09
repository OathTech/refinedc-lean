/* Copied from upstream's tutorial/VerifyThis/t03_ownership_and_refinements.c (RefinedC 2e89846b, BSD:
   docs/licenses/RefinedC-BSD.txt) for the Lean back-end's spec and proof files: the annotations' holes are rewritten in Lean
   syntax by hand — Coq `Z` is `Int`, `list Z` is `List Int`, `<>` is `≠`. The C and the annotation grammar are
   unchanged. */
#include <stddef.h>
#include <refinedc.h>
#include "../talloc.h"

typedef struct [[rc::refined_by("xs : {List Int}")]]
[[rc::typedef("list_t : {xs ≠ []} @ optional<&own<...>, null>")]]
[[rc::exists("y : Int", "ys : {List Int}")]]
[[rc::constraints("{xs = y :: ys}")]]
list_node {
  [[rc::field("y @ int<i32>")]]
  int val;
  [[rc::field("ys @ list_t")]]
  struct list_node *next;
} *list_t;

/*

xs @ list_t :=
{xs <> []} @ optional<&own<
  ∃ y ys, struct<struct_list_node, y @ int<i32>, ys @ list_t> & {xs = y :: ys}>
  , null>

*/


[[rc::parameters("p : loc", "xs : {List Int}", "ys : {List Int}")]]
[[rc::args("p @ &own<xs @ list_t>", "ys @ list_t")]]
[[rc::ensures("own p : {xs ++ ys} @ list_t")]]
void append(list_t *l, list_t k) {
  if(*l == NULL) {
    *l = k;
  } else {
    append(&(*l)->next, k);
  }
}

[[rc::requires("[talloc_initialized]")]]
void test() {
  struct list_node * node1 = talloc(sizeof(struct list_node));
  node1->val = 1; node1->next = NULL;
  struct list_node * node2 = talloc(sizeof(struct list_node));
  node2->val = 2; node2->next = NULL;
  append(&node1, node2);
  if(node1 != NULL) {
    assert(node1->val == 1);
  }
}
