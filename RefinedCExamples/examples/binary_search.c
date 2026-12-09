/* Copied from upstream's examples/binary_search.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean
   back-end's spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — Coq
   `Z`/`nat`/`bool`/`type` are `Int`/`Nat`/`Bool`/`RefinedType GF`, `list (loc * Z)` is `List (loc × Int)`, `(…)%nat`
   drops its scope, `<=` is `≤`, `length ls` is `ls.length`, stdpp's `ls.*2 !! i = Some y` is `(ls.map Prod.snd)[i]? =
   some y`, `f <$> ls` is `ls.map f`, Coq's `StronglySorted R l` is the dictionary's `List.Pairwise R l` and `Transitive
   R` the dictionary's `Transitive R` (`RefinedC/Caesium/base.lean`), `Is_true b` (a `bool` in a proposition) is `b =
   true`, `Z.le x y` is `x ≤ y`, the `@` of a Coq-term hole is the port's `@@`, the function-pointer hole's `fn(…)` is
   the typing package's notation of the same shape (`∃ (b) : (bool)` is `∃ b : Bool`); the side file
   binary_search_extra.lean beside this copy is upstream's binary_search_extra.v in Lean (the `rc::import` below); the
   `rc::tactics` holes are the author's text in Lean's tactic syntax on the port's fronts (`all:` is `liAllGoals`, `try`
   is `liTry`, `apply:` is `liApply`, `by` adds `liAllGoals done`, `repeat constructor` is `liRepeat liConstructor`,
   `lia` is `liLia`, `apply _` is `liExact inferInstance`, the goal selector `[solve_goal|..]; solve_goal` the
   multi-goal `solve_goal` once) — where a step has no front in the port its upstream name stands: stdpp's `revert
   select`, ssreflect's `destruct …; [ … |]`/`exfalso`/`=> //` of `binary_search`'s first and `test`'s third hole, so
   those two proof modules stop at the name. The C and the annotation grammar are unchanged.
   */
#include <stddef.h>
#include <stdbool.h>
#include <refinedc.h>
#include <refinedc_malloc.h>

//@rc::import binary_search_extra from RefinedCExamples.examples.binary_search

typedef bool (*comp_fn)(void *, void *);

[[rc::parameters("R : {Int → Int → Prop}", "ls : {List (loc × Int)}", "x : Int", "p : loc", "ty : {Int → RefinedType GF}", "px : loc")]]
[[rc::args("function_ptr<{fn(∀ (x, y, px, py) : Int × Int × loc × loc; px @@ &own (ty x), py @@ &own (ty y); True) → ∃ b : Bool, b @@ builtin_boolean; px ◁ₗ ty x ∗ py ◁ₗ ty y ∗ ⌜b = true ↔ R x y⌝}>",
      "p @ &own<array<void*, {ls.map (fun x => (x.1 @@ &own (ty x.2) : RefinedType GF))}>>", "{ls.length} @ int<size_t>", "px @ &own<{ty x}>")]]
[[rc::requires("{List.Pairwise R (ls.map Prod.snd)}", "{Transitive R}")]]
[[rc::exists("n : Nat")]]
[[rc::returns("n @ int<size_t>")]]
[[rc::ensures("{∀ i y, i < n → (ls.map Prod.snd)[i]? = some y → R y x}",
              "{∀ i y, n ≤ i → (ls.map Prod.snd)[i]? = some y → ¬ R y x}")]]
[[rc::ensures("own p : array<void*, {ls.map (fun x => (x.1 @@ &own (ty x.2) : RefinedType GF))}>")]]
[[rc::ensures("own px : ty<x>")]]
[[rc::tactics("liAllGoals (liTry ([revert select (∀ i j, _ → _ → ¬ R _ _); apply; [|apply list_lookup_fmap_Some; eexists (_, _); naive_solver]; solve_goal]; liAllGoals done))")]]
[[rc::tactics("liAllGoals (liTry (liApply binary_search_cond_1; solve_goal; liAllGoals done))")]]
[[rc::tactics("liAllGoals (liTry (liApply binary_search_cond_2; solve_goal; liAllGoals done))")]]
size_t binary_search(comp_fn comp, void **xs, size_t n, void *x) {
  size_t l = 0, r = n;
  [[rc::exists("vl : Nat", "vr : Nat")]]
  [[rc::inv_vars("l : vl @ int<size_t>", "r : vr @ int<size_t>")]]
  [[rc::constraints("{vl ≤ vr}", "{vr ≤ ls.length}")]]
  [[rc::constraints("{∀ i y, i < vl → (ls.map Prod.snd)[i]? = some y → R y x}",
                    "{∀ i y, vr ≤ i → (ls.map Prod.snd)[i]? = some y → ¬ R y x}")]]
  while(l < r) {
    size_t k = l + (r - l) / 2;
    if (comp(xs[k], x)) {
      l = k + 1;
      } else {
      r = k;
    }
  }
  return l;
}

[[rc::parameters("x : Int", "y : Int", "px : loc", "py : loc")]]
[[rc::args("px @ &own<x @ int<size_t>>", "py @ &own<y @ int<size_t>>")]]
[[rc::exists("b : Bool")]]
[[rc::returns("b @ builtin_boolean")]]
[[rc::ensures("own px : x @ int<size_t>", "own py : y @ int<size_t>", "{b = true ↔ x ≤ y}")]]
bool compare_int(void *x, void *y) {
  size_t *xi = x, *yi = y;
  return *xi <= *yi;
}

[[rc::requires("True")]]
[[rc::tactics("liAllGoals (liTry (liRepeat liConstructor; liLia; liAllGoals done))")]]
[[rc::tactics("liAllGoals (liTry (liExact inferInstance))")]]
[[rc::tactics("liAllGoals (liTry (do 4 (destruct x'; [ naive_solver liLia |]); exfalso; liApply (H0 3) => //; liLia; liAllGoals done))")]]
void test() {
  size_t *ptrs[5];
  ptrs[0] = xmalloc(sizeof(size_t));
  ptrs[1] = xmalloc(sizeof(size_t));
  ptrs[2] = xmalloc(sizeof(size_t));
  ptrs[3] = xmalloc(sizeof(size_t));
  ptrs[4] = xmalloc(sizeof(size_t));
  *ptrs[0] = 0;
  *ptrs[1] = 1;
  *ptrs[2] = 2;
  *ptrs[3] = 3;
  *ptrs[4] = 4;

  size_t needle = 2;
  int res = binary_search(compare_int, (void **)ptrs, 5, &needle);
  assert(res == 3);

  free(ptrs[0]);
  free(ptrs[1]);
  free(ptrs[2]);
  free(ptrs[3]);
  free(ptrs[4]);
}
