/* Copied from upstream's tutorial/talloc.h (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean back-end:
   the annotations' holes are rewritten in Lean syntax by hand — `nat` is `Nat`, `(8 | size)` is `8 ∣ (size : Int)` —
   upstream's divisibility at `Z` under its global `Z_scope` (`caesium/base.v:7`), `size : nat` coerced by `Z.of_nat`,
   the dictionary's `(size : Int)`; written `8 ∣ size` at first, which Lean elaborates at `Nat`, where the port's `Int`
   simpl instances never fire (LEAN-PRINTER.md's L-zscope), `replicate` is `List.replicate`, the inlined definition is a
   Lean `def` (the spec module's section binds `GF`). The C and the annotation grammar are unchanged. */
#pragma once
#include <stddef.h>

//@rc::inlined def talloc_initialized : IProp GF := initialized "allocator_state" ()

[[rc::parameters("size : Nat")]]
[[rc::args("size @ int<size_t>")]]
[[rc::requires("{size + 16 ≤ max_int size_t}", "{8 ∣ (size : Int)}",
               "[talloc_initialized]")]]
[[rc::returns("&own<uninit<{Layout size 3}>>")]]
void *talloc(size_t size);
[[rc::parameters("size : Nat")]]
[[rc::requires("[talloc_initialized]", "{8 ∣ (size : Int)}")]]
[[rc::args("size @ int<size_t>", "&own<uninit<{Layout size 3}>>")]]
void tfree(size_t size, void *ptr);

[[rc::parameters("size : Nat", "n : Nat")]]
[[rc::args("size @ int<size_t>", "n @ int<size_t>")]]
[[rc::requires("{size * n + 16 ≤ max_int size_t}", "{8 ∣ (size : Int)}", "[talloc_initialized]")]]
[[rc::returns("&own<array<{Layout size 3}, {List.replicate n (uninit (Layout size 3))}>>")]]
void *talloc_array(size_t size, size_t n);

[[rc::parameters("size : Nat", "n : Nat")]]
[[rc::requires("[talloc_initialized]")]]
[[rc::requires("{size * n ≤ max_int size_t}", "{8 ∣ (size : Int)}")]]
[[rc::args("size @ int<size_t>", "n @ int<size_t>", "&own<array<{Layout size 3}, {List.replicate n (uninit (Layout size 3))}>>")]]
void tfree_array(size_t size, size_t n, void *ptr);
