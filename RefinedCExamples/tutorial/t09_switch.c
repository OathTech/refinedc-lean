/* Copied from upstream's tutorial/t09_switch.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean
   back-end's spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — Coq `nat`/`Z` are
   `Nat`/`Int`, `if bool_decide P then … else …` is `bif decide P then … else …` (the `bool` match, the counterparts'
   spelling of upstream's `if` on `bool`: `RefinedC/Tactics/Reduction.lean`'s `bif` rule), a `(…)%nat` hole is a `Nat`
   ascription with the coercion to the carrier's `Int` outside it as Coq's `Z.of_nat` is, the `rc::requires` arithmetic
   at upstream's carrier `Int` (L-zscope). The C and the annotation grammar are unchanged.
   */
#include <refinedc.h>

[[rc::parameters("i : Nat")]]
[[rc::args("i @ int<i32>")]]
[[rc::returns("{(bif decide (i ≤ 4) then 4 else i : Nat)} @ int<i32>")]]
int test_switch(int i){
  int o = i;

  switch (i) {
  case 0: o++;
  case 1: o++;
  case 2: o++;
  case 3: o++;
  }

  return o;
}

[[rc::parameters("i : Nat")]]
[[rc::args("i @ int<i32>")]]
[[rc::requires("{(i : Int) + 1 ≤ max_int i32}")]]
[[rc::returns("{(bif decide (i ≤ 4) then 5 else i + 1 : Nat)} @ int<i32>")]]
int test_switch_default(int i){
  int o = i;

  switch (i) {
  case 0:  o++;
  case 1:  o++;
  case 2:  o++;
  case 3:  o++;
  default: o++;
  }

  return o;
}

[[rc::parameters("i : Nat")]]
[[rc::args("i @ int<i32>")]]
[[rc::returns("{(bif decide (i ≤ 4) then i + 1 else i : Nat)} @ int<i32>")]]
int incr_less_than_5(int i){
  int o = i;

  switch (i) {
  case 0:  o++; break;
  case 1:  o++; break;
  case 2:  o++; break;
  case 3:  o++; break;
  case 4:  o++; break;
  }

  return o;
}

[[rc::parameters("i : Int")]]
[[rc::args("i @ int<i32>")]]
[[rc::requires("{0 < i}", "{i + 3 ≤ max_int i32}")]]
[[rc::returns("i @ int<i32>")]]
int duffs_identity(int i){
  int o = 0;

  int n = (i + 3) / 4;
  switch (i % 4) {
  case 0: [[rc::exists("n : Int")]]
          [[rc::inv_vars("n : n @ int<i32>")]]
          [[rc::inv_vars("o : {i - 4 * n} @ int<i32>")]]
          [[rc::constraints("{0 ≤ n}")]]
          do { o++;
  case 3:      o++;
  case 2:      o++;
  case 1:      o++;
            --n;
          } while (n > 0);
  }

  return o;
}
