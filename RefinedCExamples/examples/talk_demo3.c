/* Copied from upstream's examples/talk_demo3.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean
   back-end's spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — Coq `Z` is `Int`,
   `list Z` is `List Int`, `<>` is `≠`. The C and the annotation grammar are unchanged.
   */
#include <stddef.h>
#include <refinedc.h>
#include <refinedc_malloc.h>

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


[[rc::parameters("p : loc")]]
[[rc::args("p @ &own<list_t>", "list_t")]]
[[rc::ensures("own p : list_t")]]
void append(list_t *l, list_t k) {
  if(*l == NULL) {
    *l = k;
  } else {
    append(&(*l)->next, k);
  }
}

/* [[rc::requires("True")]] */
void test() {
  struct list_node * node1 = xmalloc(sizeof(struct list_node));
  node1->val = 1; node1->next = NULL;
  struct list_node * node2 = xmalloc(sizeof(struct list_node));
  node2->val = 2; node2->next = NULL;
  append(&node1, node2);
  if(node1 != NULL) {
    assert(node1->val == 1);
  }
}
