/* Copied from upstream's examples/simple_union.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean
   back-end's spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — the inlined `Inductive
   item_ref type` is a Lean `inductive` over the section's `GF` (as `examples/mutable_map.c`'s copy spells it: `item_ref
   GF`, its `Arguments` lines implicit), Coq `Z` is `Int`, `type` is `RefinedType GF`, a bare constructor in a hole is
   qualified (`item_ref.Empty`, `item_ref.Entry`). The C and the annotation grammar are unchanged.
   */
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>
#include <refinedc.h>

#define ITEM_EMPTY ((size_t)0)
#define ITEM_ENTRY ((size_t)1)
#define ITEM_TOMBSTONE ((size_t)2)

//@rc::inlined
//@inductive item_ref (GF : BundledGFunctors) [TypeG GF] : Type where
//@  | Empty
//@  | Entry (key : Int) (ty : RefinedType GF)
//@  | Tombstone (key : Int)
//@rc::end

struct
[[rc::tagged_union("{item_ref GF}")]]
item {
  size_t tag;

  union item_union {
    [[rc::union_tag("Empty")]]
    struct empty {
        [[rc::field("int<size_t>")]]
        size_t dummy; // TODO should empty struct be allowed / supported?
    } empty;

    [[rc::union_tag("Entry (key : Int) (ty : {RefinedType GF})")]]
    struct entry {
        [[rc::field("key @ int<size_t>")]]
        size_t key;
        [[rc::field("&own<ty>")]]
        void* value;
    } entry;

    [[rc::union_tag("Tombstone (key : Int)")]]
    struct tombstone {
        [[rc::field("key @ int<size_t>")]]
        size_t key;
    } tombstone;
  } u;
};

[[rc::parameters("i : loc")]]
[[rc::args("i @ &own<uninit<struct_item>>")]]
[[rc::ensures("own i : {item_ref.Empty} @ item")]]
void test_item_set_empty(struct item *i) {
    i->tag = ITEM_EMPTY;
    i->u.empty.dummy = 0;
}

[[rc::parameters("i : loc", "k : Int", "ty : {RefinedType GF}")]]
[[rc::args("i @ &own<uninit<struct_item>>", "k @ int<size_t>", "&own<ty>")]]
[[rc::ensures("own i : {item_ref.Entry k ty} @ item")]]
void test_item_set_entry(struct item *i, size_t key, void *val) {
    i->tag = ITEM_ENTRY;
    i->u.entry.key = key;
    i->u.entry.value = val;
}

[[rc::parameters("i : loc", "x : {item_ref GF}", "k : Int")]]
[[rc::args("i @ &own<x @ item>", "k @ int<size_t>")]]
[[rc::returns("int<size_t>")]]
[[rc::ensures("own i : item")]]
size_t test_item_modify_entry(struct item *i, size_t key) {
    size_t old_key;

    if (i->tag == ITEM_ENTRY) {
        old_key = i->u.entry.key;
        i->tag = ITEM_TOMBSTONE;
        i->u.tombstone.key = key;
        return old_key;
    }
    return key;
}
