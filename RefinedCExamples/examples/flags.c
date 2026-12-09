/* Copied from upstream's examples/flags.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean back-end's
   spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — Coq `nat` is `Nat`, the inlined
   `Record`/`Definition` are a Lean `structure`/`def` (`Z.testbit` the port's, the definition's `n` at `Int` as Coq
   infers it, the use coerced), the `rc::requires` arithmetic at upstream's carrier `Int` (L-zscope), a projection
   `flag1 fs` is `fs.flag1`; `sum` is upstream's `rc::trust_me`, no theorem. The C and the annotation grammar are
   unchanged. */
#include <stdint.h>

//@rc::inlined
//@structure Flags where
//@  flag1 : Bool
//@  flag2 : Bool
//@
//@def nat_encodes_flags (n : Int) (fs : Flags) : Prop :=
//@  Z.testbit n 0 = fs.flag1 ∧
//@  Z.testbit n 1 = fs.flag2 ∧
//@  ∀ k : Int, k > 1 → ¬ Z.testbit n k
//@rc::end

typedef struct
[[rc::refined_by("f : Flags")]]
[[rc::exists("n : Nat")]]
[[rc::constraints("{nat_encodes_flags n f}")]]
flags {
  [[rc::field("n @ int<u8>")]]
  uint8_t flags;
} flags_t;

#define IS_SET(f, n) (((f).flags >> (n)) & 1)

[[rc::parameters("fs : Flags", "n1 : Nat", "n2 : Nat")]]
[[rc::args("fs @ flags", "n1 @ int<u32>", "n2 @ int<u32>")]]
[[rc::requires("{(n1 : Int) + n2 ≤ max_int u32}")]]
[[rc::returns("{(if fs.flag1 then n1 else 0) + (if fs.flag2 then n2 else 0)} @ int<u32>")]]
[[rc::trust_me]] // FIXME automation
unsigned int sum(flags_t f, unsigned int arg1, unsigned int arg2){
  unsigned int r = 0;
  if(IS_SET(f, 0)) r += arg1;
  if(IS_SET(f, 1)) r += arg2;
  return r;
}
