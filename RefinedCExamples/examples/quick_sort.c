/* Copied from upstream's examples/quick_sort.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean
   back-end's spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — Coq `Z`/`nat` are
   `Int`/`Nat`, `list Z` is `List Int`, `<>` is `≠`, `<=`/`>=` are `≤`/`≥`, `length es` is `es.length`, stdpp's `xs !!
   index = Some pivot` is `xs[index]? = some pivot`, `<[i:=key]> ys` keeps the dictionary's insert notation, ``
   `at_type` `` is the infix `at_type`, Coq's `Permutation xs es` is the dictionary's `List.Perm xs es`
   (`RefinedC/Caesium/base.lean`); the side file quick_sort_lemmas.lean beside this copy is upstream's
   quick_sort_lemmas.v in Lean (the `rc::import` below), its `Ltac`s (`simpl_insert`, `solve_unchanged`,
   `solve_length_by_perm`, `solve_perm_by_trans`) Lean tactics of the same control flow over the port's fronts; the
   `rc::tactics` holes are the author's text in Lean's tactic syntax on the port's fronts (`all:` is `liAllGoals`, `try`
   is `liTry`, `apply:` is `liApply`, `econstructor` is `liConstructor`, `rewrite /elem_of` is `liUnfold
   Membership.mem`, `eauto` is the port's `eauto` front, `by` adds `liAllGoals done`, Coq's `;` after a step that leaves
   several goals is Lean's `<;>`, `(have ? : i = j by solve_goal)` is Lean's `have : i = j := by solve_goal`). The C and
   the annotation grammar are unchanged. */
//@rc::import quick_sort_lemmas from RefinedCExamples.examples.quick_sort

#define LOOP_INVS \
  [[rc::exists("i : Nat", "j : Nat", "key : Int", "ys : {List Int}")]] \
  [[rc::inv_vars("i : i @ int<i32>", "j : j @ int<i32>", "key : key @ int<i32>", \
                  "arr : a @ &own<array<i32, {ys at_type (int i32)}>>")]] \
  [[rc::constraints("{lo ≤ i}", "{i ≤ j}", "{j ≤ hi}", "{ys.length = es.length}")]] \
  [[rc::constraints("{unchanged lo hi ys es}")]] \
  [[rc::constraints("{partitioned lo i j hi key ys}")]] \

/* Helper function: split `arr[lo..hi]` into two parts: <= pivot and >= pivot */
[[rc::parameters("a : loc", "es : {List Int}", "lo : Nat", "hi : Nat")]]
[[rc::args("a @ &own<array<i32, {es at_type (int i32)}>>", "lo @ int<i32>", "hi @ int<i32>")]]
[[rc::requires("{es ≠ []}", "{lo < hi}", "{hi < es.length}")]]
[[rc::exists("index : Nat", "pivot : Int", "xs : {List Int}")]]
[[rc::returns("index @ int<i32>")]]
[[rc::ensures("{lo ≤ index}", "{index ≤ hi}")]]
[[rc::ensures("own a : array<i32, {xs at_type (int i32)}>")]]
[[rc::ensures("{unchanged lo hi xs es}")]]
[[rc::ensures("{List.Perm xs es}")]]
[[rc::ensures("{xs[index]? = some pivot}")]]
[[rc::ensures("{partitioned lo index index hi pivot xs}")]]
[[rc::tactics("liAllGoals (liTry simpl_insert; liTry (solve_goal; liAllGoals done))")]]
[[rc::tactics("liAllGoals (liTry (solve_unchanged; liAllGoals done))")]]
[[rc::lemmas("perm_insert_swap")]]
[[rc::lemmas("range_forall_empty")]]
[[rc::tactics("liAllGoals (liTry (liApply range_forall_extend <;> eauto <;> liConstructor <;> solve_goal; liAllGoals done))")]]
[[rc::tactics("liAllGoals (liTry (liApply range_forall_insert <;> liUnfold Membership.mem <;> solve_goal; liAllGoals done))")]]
[[rc::tactics("liAllGoals (liTry (liApply range_forall_insert <;> (have : i = j := by solve_goal) <;> liUnfold Membership.mem <;> solve_goal; liAllGoals done))")]]
int partition(int* arr, int lo, int hi)
{
  int i = lo;
  int j = hi;
  int key = arr[i];
  
  LOOP_INVS
  [[rc::constraints("{List.Perm (<[i:=key]> ys) es}")]]
  while (i < j)
  {
    LOOP_INVS
    [[rc::constraints("{List.Perm (<[i:=key]> ys) es}")]]
    while (i < j && arr[j] >= key)
    {
        --j;
    }
    arr[i] = arr[j];
    
    LOOP_INVS
    [[rc::constraints("{List.Perm (<[j:=key]> ys) es}")]]
    while (i < j && arr[i] <= key)
    {
        ++i;
    }
    arr[j] = arr[i];
  }

  arr[i] = key;
  return i;
}

/* Quick sort: sorting `arr[lo..hi]` */
[[rc::parameters("a : loc", "es : {List Int}", "lo : Int", "hi : Int")]]
[[rc::args("a @ &own<array<i32, {es at_type (int i32)}>>", "lo @ int<i32>", "hi @ int<i32>")]]
[[rc::requires("{lo ≥ 0}", "{hi < es.length}", "{es.length ≤ max_int i32}")]]
[[rc::exists("xs : {List Int}")]]
[[rc::ensures("own a : array<i32, {xs at_type (int i32)}>")]]
[[rc::ensures("{unchanged lo hi xs es}")]]
[[rc::ensures("{List.Perm xs es}")]]
[[rc::ensures("{sorted lo hi xs}")]]
[[rc::tactics("liAllGoals (liTry (solve_unchanged; liAllGoals done))")]]
[[rc::tactics("liAllGoals (liTry (solve_length_by_perm; liAllGoals done))")]]
[[rc::tactics("liAllGoals (liTry (solve_perm_by_trans; liAllGoals done))")]]
[[rc::lemmas("sorted_nil", "sorted_qsort")]]
void qsort(int* arr, int lo, int hi)
{
  if (lo < hi)
  {
      int k = partition(arr, lo, hi);
      qsort(arr, lo, k - 1);
      qsort(arr, k + 1, hi);
  }
}
