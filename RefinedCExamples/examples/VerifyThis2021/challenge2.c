/* Copied from upstream's examples/VerifyThis2021/challenge2.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for
   the Lean back-end's spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — Coq `Z`/`nat`
   are `Int`/`Nat`, `list Z` is `List Int`, `tree Z` is the side file's `tree Int`, `length l` is `l.length`, `≤` stays,
   the `@` of a Coq-term hole is the port's `@@` (`{v2 ◁ᵥ l1 @ list_t}`), stdpp's `maybe2 cons l` is the port's
   counterpart `maybe2_cons l` (`RefinedC/Lithium/base.lean`); the side file defs.lean beside this copy is upstream's
   defs.v in Lean (the `rc::import` below; its NOT PORTED list names the lemmas that have no Lean proof here); the
   `rc::lemmas` items name the side file's lemmas by upstream's names. The C and the annotation grammar are unchanged.
   */
#include <stddef.h>
#include <stdbool.h>
#include <assert.h>
#include <refinedc.h>

//#define size size_rec
#define size size_iter

//@rc::import defs from RefinedCExamples.examples.VerifyThis2021.challenge2

typedef struct
[[rc::refined_by("t: {tree Int}")]]
[[rc::typedef("tree_t : {node_data t} @ optionalO<λ (l,k,r). &own<...>>")]]
Node {
  [[rc::field("k @ int<i32>")]] int data;
  [[rc::field("l @ tree_t")]]   struct Node *prev; // left subtree
  [[rc::field("r @ tree_t")]]   struct Node *next; // right subtree
} *Ref;

//@rc::typedef (l : {List Int}) @ list_t := {maybe2_cons l} @ optionalO<λ (k, l). &own<struct<struct_Node, k @ int<i32>, uninit<void*>, l @ list_t>>>


[[rc::parameters("v: val", "l: {List Int}")]]
[[rc::args("at_value<v, l @ list_t>")]]
[[rc::requires("{l.length ≤ max_int size_t}")]]
[[rc::returns("{l.length} @ int<size_t>")]]
[[rc::ensures("v : l @ list_t")]]
size_t size_rec(Ref head){
  if(head == NULL) return 0;
  return size_rec(head->next) + 1;
}

[[rc::parameters("v: val", "l: {List Int}")]]
[[rc::args("at_value<v, l @ list_t>")]]
[[rc::requires("{l.length ≤ max_int size_t}")]]
[[rc::returns("{l.length} @ int<size_t>")]]
[[rc::ensures("v : l @ list_t")]]
size_t size_iter(Ref head){
  size_t len = 0;

  [[rc::exists("v2: val", "l1: {List Int}")]]
  [[rc::inv_vars("head: own_constrained<nonshr_constraint<{v2 ◁ᵥ l1 @@ list_t}>, value<PtrOp,v2>>")]]
  [[rc::inv_vars("len : {l.length - l1.length} @ int<size_t>")]]
  [[rc::constraints("v : wand_val<void*, {v2 ◁ᵥ l1 @@ list_t}, l @ list_t>")]]
  while (head != NULL) {
    head = head->next;
    len += 1;
  }

  return len;
}

[[rc::parameters("l: {List Int}", "p: loc", "n: Nat")]]
[[rc::args("l @ list_t", "p @ &own<uninit<void*>>", "n @ int<size_t>")]]
[[rc::requires("{n ≤ l.length}")]]
[[rc::exists("t: {tree Int}", "l_rest: {List Int}")]]
[[rc::returns("t @ tree_t")]]
[[rc::ensures("own p: l_rest @ list_t")]]
[[rc::ensures("{list_tree_eq_aux n l t l_rest}")]]
[[rc::lemmas("list_tree_eq_aux_Node_Z")]]
[[rc::lemmas("list_tree_eq_aux_is_Some")]]
[[rc::lemmas("list_tree_eq_aux_le")]]
Ref dll_to_bst_rec(Ref head, Ref *right, size_t n){
  Ref root, left, temp;

  if(n == 0){
    *right = head;
    return NULL;
  }

  left = dll_to_bst_rec(head, &root, n / 2);
  root->prev = left;

  temp = dll_to_bst_rec(root->next, right, n - n/2 - 1);
  root->next = temp;

  return root;
}

[[rc::parameters("l: {List Int}")]]
[[rc::args("l @ list_t")]]
[[rc::requires("{l.length ≤ max_int size_t}")]]
[[rc::exists("t: {tree Int}")]]
[[rc::returns("t @ tree_t")]]
[[rc::ensures("{list_tree_eq l t}")]]
[[rc::lemmas("tree_list_eq_full_length")]]
Ref dll_to_bst(Ref head){
  size_t n = size(head);
  Ref right;
  return dll_to_bst_rec(head, &right, n);
}
