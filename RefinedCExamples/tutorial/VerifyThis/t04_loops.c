/* Copied from upstream's tutorial/VerifyThis/t04_loops.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the
   Lean back-end's spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — Coq `Z` is `Int`,
   `list Z` is `List Int`, `<>` is `≠`, `rev l` is `l.reverse`, the `@` of a Coq-term hole is the port's `@@`. The C and
   the annotation grammar are unchanged. */
#include <stddef.h>
#include <refinedc.h>
//@rc::import List from RefinedC.LeanSupport (for proofs only)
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

list_t reverse_1(list_t l) {
  list_t reversed, tmp;
  reversed = NULL;
  while (l != NULL) {
    tmp = l->next;
    l->next = reversed;
    reversed = l;
    l = tmp;
  }
  return reversed;
}

[[rc::parameters("xs : {List Int}")]]
[[rc::args("xs @ list_t")]]
[[rc::returns("{xs.reverse} @ list_t")]]
list_t reverse_2(list_t l) {
  list_t reversed, tmp;
  reversed = NULL;
  [[rc::exists("l1 : {List Int}", "l2 : {List Int}")]]
  [[rc::inv_vars("reversed : l1 @ list_t", "l : l2 @ list_t")]]
  [[rc::constraints("{xs = l1.reverse ++ l2}")]]
  while (l != NULL) {
    tmp = l->next;
    l->next = reversed;
    reversed = l;
    l = tmp;
  }
  return reversed;
}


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

void append_loop_1(list_t *l, list_t k) {
  list_t *end = l;
  while(*end != NULL) {
    end = &(*end)->next;
  }
  *end = k;
}

[[rc::parameters("p : loc", "xs : {List Int}", "ys : {List Int}")]]
[[rc::args("p @ &own<xs @ list_t>", "ys @ list_t")]]
[[rc::ensures("own p : {xs ++ ys} @ list_t")]]
void append_loop_2(list_t *l, list_t k) {
  list_t *end = l;
  [[rc::exists("pl : loc", "xs_suffix : {List Int}")]]
  [[rc::inv_vars("end : pl @ &own<xs_suffix @ list_t>")]]
  [[rc::inv_vars("l : p @ &own<wand<{pl ◁ₗ (xs_suffix ++ ys) @@ list_t}, {xs ++ ys} @ list_t>>")]]
  while(*end != NULL) {
    end = &(*end)->next;
  }
  *end = k;
}
