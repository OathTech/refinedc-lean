/* Copied from upstream's examples/VerifyThis2021/challenge1.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for
   the Lean back-end's spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — Coq
   `Z`/`nat`/`bool`/`type` are `Int`/`Nat`/`Bool`/`RefinedType GF`, `list Z` is `List Int`, `list type` is `List
   (RefinedType GF)`, `length A` is `A.length`, `drop n A` is `A.drop n`, `Z.to_nat i` is `i.toNat`, `S i` is `i + 1`,
   `Some`/`None` are `some`/`none`, `last ps`/`head ps` are `ps.getLast?`/`ps.head?`, `NoDup ps` is `ps.Nodup`, `A ≡ₚ B`
   is the dictionary's `List.Perm A B`, Coq's `Sorted Z.ge l`/`Sorted Z.le l` the dictionary's `Sorted (· ≥ ·)
   l`/`Sorted (· ≤ ·) l` (`RefinedC/Caesium/base.lean`), `if b then … else …` on a `bool` the dictionary's `bif b then …
   else …`, `f <$> ps` is `ps.map f` with the `array` type written in the typing package's term form, `a <= b < c` is `a
   ≤ b ∧ b < c`, `` `at_type` `` is `at_type`, the `@` of a Coq-term hole is the port's `@@`; the side file
   challenge1_lemmas.lean beside this copy is the upstream's challenge1_lemmas.v in Lean as far as it is ported (the
   `rc::import` below; its NOT PORTED list names the lemmas without a Lean proof here, so the holes naming them stop at
   the name); the `rc::tactics` holes are the author's text in Lean's tactic syntax on the port's fronts (`all:` is
   `liAllGoals`, `try` is `liTry`, `apply:` is `liApply`, `by` adds `liAllGoals done`, `lia` is `liLia`) — where a step
   has no front in the port its upstream name stands: ssreflect's `=> //`, `destruct …`, `eexists`, `rewrite … ?…
   -?…/=`, `have := … ltac:(done)`, `change … with … in *`, stdpp's `revert select`, `naive_solver lia`,
   `simplify_eq/=`, `case_bool_decide`, `erewrite`, so both proof modules stop at a name. The C and the annotation
   grammar are unchanged. */
#include <stddef.h>
#include <stdbool.h>

//@rc::import challenge1_lemmas from RefinedCExamples.examples.VerifyThis2021.challenge1

// Verification task 1: implicitly verified
[[rc::parameters("A : {List Int}", "p : loc")]]
[[rc::args("p @ &own<array<i32, {A at_type int i32}>>", "{A.length} @ int<i32>")]]
[[rc::requires("{0 < A.length}")]]
[[rc::exists("Aret : {List Int}", "b : Bool")]]
[[rc::returns("b @ builtin_boolean")]]
[[rc::ensures("own p : array<i32, {Aret at_type int i32}>")]]
// Verification task 4 and 5: (see Definition of next_perm in challenge1_lemmas.v)
[[rc::ensures("{next_perm A (bif b then (some Aret) else none)}")]]
// Verification task 4:
[[rc::ensures("{bif b then True else A = Aret}")]]
// Verification task 3:
[[rc::ensures("{List.Perm A Aret}")]]

[[rc::tactics("liAllGoals (liTry (liApply next_perm_implies_perm))")]]
[[rc::tactics("liAllGoals (liTry (liApply next_perm_end; destruct i; liAllGoals done))")]]
[[rc::tactics("liAllGoals (liTry (liApply next_perm_next; solve_goal; liAllGoals done))")]]
[[rc::tactics("liAllGoals (liTry (liApply Sorted_small; solve_goal; liAllGoals done))")]]
[[rc::tactics("liAllGoals (liTry (liApply NPSStep; liTry (liApply next_partial_swap_mono;[done|..]); liTry liLia; liTry done; rewrite Z2Nat.inj_add ?Nat.sub_1_r -?Nat.add_pred_r/= ?Nat.add_0_r ?Nat.succ_pred;[|lia..]))")]]
[[rc::tactics("liAllGoals (liTry (liApply NPSBase => //; liTry liLia; have <-: Z.to_nat j = e; [ by have := next_end_gt (Z.to_nat j) _ _ _ _ _ ltac:(done) ltac:(done) ltac:(done); lia|]))")]]
[[rc::tactics("liAllGoals (liTry (liApply swap_intro; liAllGoals done))")]]
[[rc::tactics("liAllGoals (liTry (eexists _, _; liAllGoals done))")]]
[[rc::tactics("liAllGoals (liTry (destruct (decide (i = j)); [ | lia]; subst; have := (next_start_lt _ _ _ _ ltac:(done) ltac:(done) ltac:(done)); lia; liAllGoals done))")]]
[[rc::tactics("liAllGoals (liTry (eexists _; split; [done|]; destruct (decide (e = Z.to_nat j)); [subst |lia]; change (Z.to_nat 1) with 1%nat in *; revert select (next_end _ _ _) => -[?]; naive_solver lia; liAllGoals done))")]]
[[rc::tactics("liAllGoals (liTry (erewrite drop_S => //; rewrite Nat.sub_1_r Nat.succ_pred; [|lia]; liApply Sorted_cons => //; erewrite drop_S => //; by constructor; liAllGoals done))")]]
[[rc::tactics("liAllGoals (liTry (have [//|e ?] := next_end_exists (Z.to_nat i) A _ _ ltac:(done) ltac:(done); eexists _; split; [done| by liApply next_end_upper]; liAllGoals done))")]]
bool next(int A[], int size) {
  int i = size - 1;

#define LOOP_INV \
  [[rc::exists("Acur : {List Int}", "i : Int")]] \
  [[rc::inv_vars("A : p @ &own<array<i32, {Acur at_type int i32}>>")]] \
  [[rc::inv_vars("i : i @ int<i32>")]] \
  [[rc::constraints("{Acur.length = A.length}", "{A.length ≤ max_int i32}")]]

  LOOP_INV
  [[rc::constraints("{0 ≤ i ∧ i < A.length}")]]
  [[rc::constraints("{Sorted (· ≥ ·) (A.drop i.toNat)}")]]
  [[rc::constraints("{Acur = A}")]]
  while(i > 0 && A[i - 1] >= A[i]) {
    i = i - 1;
  }

  if (i <= 0) {
    return false;
  }

  int j = size - 1;
  LOOP_INV
  [[rc::exists("j : Int")]]
  [[rc::inv_vars("j : j @ int<i32>")]]
  [[rc::constraints("{0 < i ∧ i < A.length}")]]
  [[rc::constraints("{i ≤ j ∧ j < A.length}")]]
  [[rc::constraints("{∃ e, next_end i.toNat e A ∧ e ≤ j}")]]
  [[rc::constraints("{next_start i.toNat A}")]]
  [[rc::constraints("{Acur = A}")]]
  while(A[j] <= A[i-1]) {
    j = j - 1;
  }

  int temp = A[i - 1];
  A[i - 1] = A[j];
  A[j] = temp;


  j = size - 1;
  LOOP_INV
  [[rc::exists("j : Int", "s : Nat")]]
  [[rc::inv_vars("j : j @ int<i32>")]]
  [[rc::constraints("{next_start s A}")]]
  [[rc::constraints("{0 < i ∧ i ≤ j + 1}")]]
  [[rc::constraints("{s ≤ i}")]]
  [[rc::constraints("{j < A.length}")]]
  [[rc::constraints("{next_partial_swap s i.toNat j.toNat Acur A}")]]
  while(i < j) {
    temp = A[i];
    A[i] = A[j];
    A[j] = temp;
    i = i + 1;
    j = j - 1;
  }

  return true;
}


typedef struct [[rc::refined_by("l: {List (RefinedType GF)}")]]
               [[rc::typedef("list_t : {maybe2_cons l} @ optionalO<λ (ty, l). &own<...>>")]]
list {
    [[rc::field("&own<ty>")]]
    void *head;

    [[rc::field("l @ list_t")]]
    struct list *tail;
} *list_t;

[[rc::returns("{[]} @ list_t")]]
list_t list_new();

[[rc::parameters("p : loc", "l : {List (RefinedType GF)}", "ty : {RefinedType GF}")]]
[[rc::args("p @ &own<l @ list_t>", "&own<ty>")]]
[[rc::ensures("own p : {l ++ [ty]} @ list_t")]]
void list_snoc(list_t *l, void *x);

[[rc::parameters("p : loc", "A : {List Int}")]]
[[rc::args("p @ &own<array<i32, {A at_type int i32}>>", "{A.length} @ int<i32>")]]
[[rc::exists("Asorted : {List Int}")]]
[[rc::ensures("own p: array<i32, {Asorted at_type int i32}>")]]
[[rc::ensures("{List.Perm Asorted A}", "{Sorted (· ≤ ·) Asorted}")]]
void sort(int A[], int size);

[[rc::parameters("p : loc", "A : {List Int}")]]
[[rc::args("p @ &own<array<i32, {A at_type int i32}>>", "{A.length} @ int<i32>")]]
[[rc::returns("&own<array<i32, {A at_type int i32}>>")]]
[[rc::ensures("own p: array<i32, {A at_type int i32}>")]]
int *copy_array(int A[], int size);

// Verification task 6: implicitly verified
[[rc::parameters("p : loc", "A : {List Int}")]]
[[rc::args("p @ &own<array<i32, {A at_type int i32}>>", "{A.length} @ int<i32>")]]
[[rc::exists("ps : {List (List Int)}")]]
[[rc::returns("{ps.map (fun p => array (GF := GF) i32 (p at_type int i32))} @ list_t")]]
[[rc::ensures("{∀ i p1 p2, ps[i]? = some p1 → ps[i + 1]? = some p2 → next_perm p1 (some p2)}")]]
[[rc::ensures("{∀ p, ps.getLast? = some p → next_perm p none}")]]
[[rc::ensures("{∀ A', 0 < A.length → List.Perm A A' → A' ∈ ps}")]]
[[rc::ensures("{ps.Nodup}")]]

[[rc::tactics("liAllGoals (liTry (liApply List.Perm.length_eq; liAllGoals done))")]]
[[rc::tactics("liAllGoals (liTry (destruct ps => //; simplify_eq/=; naive_solver; liAllGoals done))")]]
[[rc::tactics("liAllGoals (liTry (liApply all_perms; liAllGoals done))")]]
[[rc::tactics("liAllGoals (liTry (liApply perms_no_dup; liAllGoals done))")]]
[[rc::tactics("liAllGoals (liTry (liApply List.getLast?_concat; liAllGoals done))")]]
[[rc::tactics("liAllGoals (liTry (revert select (next_perm _ (Some _)) => /next_perm_implies_perm/Permutation_length; lia; liAllGoals done))")]]
[[rc::tactics("liAllGoals (case_bool_decide; [case_bool_decide; [naive_solver |lia] | ])")]]
[[rc::tactics("liAllGoals (revert select ([_] !! _ = _) => /list_lookup_singleton_Some[??]; subst)")]]
[[rc::tactics("liAllGoals (case_bool_decide; [| lia]; simplify_eq)")]]
[[rc::tactics("liAllGoals (have Heq : ps !! i = last ps by rewrite last_lookup; f_equal; lia)")]]
[[rc::tactics("liAllGoals (rewrite ->Heq in *; by simplify_eq)")]]
list_t permut(int A[], int size) {
  list_t l = list_new();
  int *copy;


  if (size == 0) {
    return l;
  }

  sort(A, size);
  copy = copy_array(A, size);
  list_snoc(&l, copy);

  [[rc::exists("ps : {List (List Int)}", "Acur : {List Int}")]]
  [[rc::inv_vars("l : {ps.map (fun p => array (GF := GF) i32 (p at_type int i32))} @ list_t")]]
  [[rc::inv_vars("A : p @ &own<array<i32, {Acur at_type int i32}>>")]]
  [[rc::constraints("{∀ i p1 p2, ps[i]? = some p1 → ps[i + 1]? = some p2 → next_perm p1 (some p2)}")]]
  [[rc::constraints("{ps.getLast? = some Acur}", "{Acur.length = A.length}", "{0 < A.length}")]]
  [[rc::constraints("{∃ Ahead, ps.head? = some Ahead ∧ List.Perm Ahead A ∧ Sorted (· ≤ ·) Ahead}", "{Acur.length = A.length}", "{0 < A.length}")]]
  while(next(A, size)) {
    copy = copy_array(A, size);
    list_snoc(&l, copy);
  }


  return l;
}
