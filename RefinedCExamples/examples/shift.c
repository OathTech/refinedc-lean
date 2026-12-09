/* Copied from upstream's examples/shift.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean back-end's
   spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — Coq `nat` is `Nat`; stdpp's `` x
   `div` 2 `` (`Z.div` under upstream's `Z_scope`, `x` coerced) is the dictionary's `Z.div x 2`; the `rc::tactics` hole
   is the author's text in Lean's tactic syntax: upstream's `by rewrite Z.shiftr_div_pow2` on the port's lemma of that
   Coq name, `Z.shiftr_eq_div_pow` (RefinedC/Caesium/base.lean), its `0 ≤ 1` premise by `liOmega`, the `done` of
   ssreflect's `by` over every goal the rewrite leaves. The C and the annotation grammar are unchanged.
   */
[[rc::parameters("x : Nat")]]
[[rc::args("x @ int<u32>")]]
[[rc::requires("{2 * x ≤ max_int u32}")]]
[[rc::returns("{2 * x} @ int<u32>")]]
unsigned int times_two(unsigned int x){
  return x << 1;
}

[[rc::parameters("x : Nat")]]
[[rc::args("x @ int<u32>")]]
[[rc::returns("{Z.div x 2} @ int<u32>")]]
[[rc::tactics("liRw [Z.shiftr_eq_div_pow _ _ (by liOmega)]; done")]]
unsigned int div_two(unsigned int x){
  return x >> 1;
}
