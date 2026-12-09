/* Adapted from RefinedC 2e89846b, tutorial/quicksort_solution.c (BSD; see NOTICE.md).
   C and contracts are preserved; annotation terms use Lean's dictionary.
   Proof annotations follow upstream's decomposition; list_proofs.lean supplies
   its mathematical lemmas and explicit permutation transport. */
#include <stddef.h>

//@rc::import list_proofs from RefinedCExamples.tutorial.quicksort_solution

typedef struct
  [[rc::refined_by("xs : {List Int}")]]
  [[rc::typedef("list_t : {xs ≠ []} @ optional<&own<...>, null>")]]
  [[rc::exists("y : Int", "ys : {List Int}")]]
  [[rc::constraints("{xs = y :: ys}")]]
list_node {
  [[rc::field("y @ int<i32>")]]
  int val;
  [[rc::field("ys @ list_t")]]
  struct list_node *next;
} *list_t;

// xs @ list_t := {xs <> []} @ optional<&own<∃ y ys,
//     struct struct_list_node [ y @ int<i32>, ys @ list_t]
//       & {xs = y :: ys}
//     >, null>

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

// TODO: iterative version of append

[[rc::parameters("p : loc", "xs : {List Int}", "z : Int")]]
[[rc::args("p @ &own<xs @ list_t>", "z @ int<i32>")]]
[[rc::returns("{xs.filter (fun v => decide (z ≤ v))} @ list_t")]]
[[rc::ensures("own p : {xs.filter (fun v => decide (v < z))} @ list_t")]]
[[rc::tactics("liAllGoals (liTry (liRw [List.filter_cons]; solve_goal))")]]
list_t partition(list_t *l, int pivot) {
  if(*l == NULL) {
    return NULL;
  } else {
    list_t rest = partition(&(*l)->next, pivot);
    list_t head = *l;
    if(pivot <= (*l)->val) {
      *l = (*l)->next;
      head->next = rest;
      return head;
    } else {
      return rest;
    }
  }
}

[[rc::parameters  ("list_l : {List Int}", "l : loc")]]
[[rc::args        ("l @ &own<list_l @ list_t>")]]
[[rc::exists      ("sorted_l : {List Int}")]]
[[rc::ensures     ("own l : sorted_l @ list_t", "{List.Perm list_l sorted_l}", "{Sorted (· ≤ ·) sorted_l}")]]
[[rc::tactics     ("liAllGoals (liTry (liApply List.Perm.trans; rotate_left; liApply List.Perm.append <;> done))")]]
[[rc::tactics     ("liAllGoals (liTry (liApply filter_permutation; intro x; lia))")]]
[[rc::tactics     ("liAllGoals (liTry (liApply sorted_append_middle_el; liAllGoals (liTry done)))")]]
[[rc::tactics     ("liAllGoals (liTry (liExact (fun (a b c : Int) => @Int.le_trans a b c)))")]]
[[rc::tactics     ("liAllGoals (liTry (liExact List.IsChain.nil))")]]
[[rc::tactics     ("liAllGoals (liTry (liApply Forall_perm_filter; liAllGoals done))")]]
[[rc::tactics     ("liAllGoals (liRefine Forall_perm_filter_mono _ _ _ _ (by assumption) ?_; intro x hx; lia)")]]
void quicksort(list_t* l) {
  if(*l == NULL) {
    return;
  } else {
    int pivot = (*l)->val;
    list_t higher = partition(l, pivot);
    quicksort(&higher);
    quicksort(l);
    append(l, higher);
  }
}
