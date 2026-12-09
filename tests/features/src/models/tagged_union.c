#include <stddef.h>
/* Generated tagged-union model.
 * Contract: Initializes the value variant with exact payload seven.
 * Reference: pinned RefinedC examples/simple_union.c.
 */
#ifdef REFINEDC_LEAN
//@rc::inlined inductive Variant where | Empty | Value (n : Int)
#else
//@rc::inlined Inductive Variant := Empty | Value (n : Z).
#endif
struct [[rc::tagged_union("Variant")]]
item { size_t tag; union data {
[[rc::union_tag("Empty")]]
struct empty { [[rc::field("int<size_t>")]]
size_t unused; } empty;
#ifdef REFINEDC_LEAN
[[rc::union_tag("Value (n : Int)")]]
#else
[[rc::union_tag("Value (n : Z)")]]
#endif
struct value { [[rc::field("n @ int<size_t>")]]
size_t value; } value;
} data; };
[[rc::parameters("p : loc")]]
[[rc::args("p @ &own<uninit<struct_item>>")]]
#ifdef REFINEDC_LEAN
[[rc::ensures("own p : {Variant.Value 7} @ item")]]
#else
[[rc::ensures("own p : {Value 7} @ item")]]
#endif
void tagged_union(struct item *p) { p->tag=1; p->data.value.value=7; }
