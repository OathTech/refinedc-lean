/* Copied from upstream's tutorial/talloc_internal.h (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean
   back-end: the annotations' holes are rewritten in Lean syntax by hand — `list nat` is `List Nat`, stdpp's `maybe2
   cons sizes` is the port's `maybe2_cons sizes` (`RefinedC/Lithium/base.lean`), `(nat * _)` is `(Nat × _)`, `(8 |
   size)` is `8 ∣ (size : Int)` — upstream's divisibility at `Z` under its global `Z_scope` (`caesium/base.v:7`), `size
   : nat` coerced by `Z.of_nat`, the dictionary's `(size : Int)`; written `8 ∣ size` at first, which Lean elaborates at
   `Nat`, where the port's `Int` simpl instances never fire (LEAN-PRINTER.md's L-zscope), `Own` is `.Own`. The C and the
   annotation grammar are unchanged. */
#pragma once
#include <spinlock.h>
#include "talloc.h"

typedef struct [[rc::refined_by("sizes : {List Nat}")]]
               [[rc::typedef("alloc_entry_t : {maybe2_cons sizes} @ optionalO<λ (size, l) : {(Nat × _)}. &own<...>>")]]
               [[rc::size("{Layout size 3}")]]
               [[rc::constraints("{8 ∣ (size : Int)}")]] alloc_entry {
    [[rc::field("size @ int<size_t>")]]
    size_t size;

    [[rc::field("l @ alloc_entry_t")]]
    struct alloc_entry *next;
}* alloc_entry_t;

struct [[rc::typedef("alloc_state : ...")]]
       [[rc::exists("lid: lock_id")]] alloc_state {
    [[rc::field("spinlock<lid>")]]
    struct spinlock lock;

    [[rc::field("tylocked<lid, {\"data\"}, alloc_entry_t>")]]
    alloc_entry_t data;
};

[[rc::requires("[global_with_type \"allocator_state\" .Own (uninit struct_alloc_state)]")]]
[[rc::ensures("[talloc_initialized]")]]
void init_talloc();
