/* Copied from upstream's tutorial/t07_arrays.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean
   back-end's spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — Coq `nat`/`Z` are
   `Nat`/`Int`, `list Z` is `List Int`, stdpp's `l !! i = Some v` is `l[i]? = some v`, `<[i:=v]>l` keeps the port's
   notation `<[i := v]> l` (the dictionary's list instance: `l.set i v`), `take n l`/`length l` are `l.take
   n`/`l.length`, the `%nat` scopes go (what they scoped stays at `Nat`: `(n ≤ length elts)%nat`, `min_array`'s loop
   constraints; `2 < length elts` is `Z.lt` over `Z.of_nat` in the oracle, so `2 < (elts.length : Int)` — L-zscope), ``
   `at_type` `` is the typing package's infix `at_type`; the side file t07_arrays_extra.lean beside this copy is
   upstream's t07_arrays_extra.v in Lean (the `rc::import` below); the `rc::tactics` hole is the author's text in Lean's
   tactic syntax. The C and the annotation grammar are unchanged. */
#include <stddef.h>
#include <stdbool.h>
#include <assert.h>
#include <refinedc.h>

//@rc::import t07_arrays_extra from RefinedCExamples.tutorial.t07_arrays

[[rc::parameters("ar : loc", "elts : {List Int}", "i : Nat", "j : Nat", "v1 : Int", "v2 : Int")]]
[[rc::args("ar @&own<array<i32, {elts at_type (int i32)}>>")]]
[[rc::args("i @ int<i32>", "j @ int<i32>")]]
[[rc::requires("{elts[i]? = some v1}", "{elts[j]? = some v2}", "{i ≠ j}")]]
[[rc::ensures("own ar : array<i32, {(<[j := v1]> (<[i := v2]> elts)) at_type (int i32)}>")]]
void permute(int* ar, int i, int j){
  int k = ar[i];
  ar[i] = ar[j];
  ar[j] = k;
}

[[rc::parameters("ar : loc", "elts : {List Int}", "n : Nat")]]
[[rc::args("ar @ &own<array<i32, {elts at_type (int i32)}>>", "n @ int<i32>")]]
[[rc::requires("{2 < (elts.length : Int)}")]]
[[rc::ensures("own ar : array<i32, {elts at_type (int i32)}>")]]
void use_permute(int* ar, int n) {
  permute(ar, 1, 2);
  permute(ar, 1, 2);
}

[[rc::parameters("ar : loc", "elts : {List Int}", "n : Nat")]]
[[rc::args("ar @&own<array<i32, {elts at_type (int i32)}>>")]]
[[rc::args("n @ int<i32>")]]
[[rc::requires("{n ≤ elts.length}")]]
[[rc::returns("{n ≠ 0} @ optional<\
               ∃ i : Nat. i @ int<i32> & {index_of_min_list_Z (elts.take n) i}, \
               {-1} @ int<i32>>")]]
[[rc::ensures("own ar : array<i32, {elts at_type (int i32)}>")]] // NEW
[[rc::lemmas("index_of_min_list_Z_take_1")]]
[[rc::lemmas("index_of_min_list_Z_take_last")]]
[[rc::lemmas("index_of_min_list_Z_take_not_last")]]
[[rc::tactics("liAllGoals (liTry ((have : i = n := by liOmega); solve_goal))")]]
int min_array(int* ar, int n){
  if(n == 0) return -1;

  int res = 0;

  [[rc::exists("res : Nat", "i : Nat")]]
  [[rc::inv_vars("res : res @ int<i32>")]]
  [[rc::inv_vars("i : i @ int<i32>")]]
  [[rc::constraints("{i ≤ n}")]]
  [[rc::constraints("{res < min i n}")]]
  [[rc::constraints("{n ≤ elts.length}")]]
  [[rc::constraints("{index_of_min_list_Z (elts.take i) res}")]]
  for(int i = 1; i < n; i++){
    if(ar[i] < ar[res]) res = i;
  }

  return res;
}
