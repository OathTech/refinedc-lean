/* Nonempty recursive model unfolding.
 * Contract: Returns the head value and preserves the complete original list.
 * Reference: pinned RefinedC tutorial/t03_list.c.
 */
#include <stddef.h>
#ifdef REFINEDC_LEAN
typedef struct [[rc::refined_by("xs : {List Int}")]]
[[rc::typedef("list_t : {maybe2_cons xs} @ optionalO<λ (n, tail). &own<...>, null>")]]
#else
typedef struct [[rc::refined_by("xs : {list Z}")]]
[[rc::typedef("list_t : {maybe2 cons xs} @ optionalO<λ (n, tail). &own<...>, null>")]]
#endif
node {
[[rc::field("n @ int<i32>")]]
int value;
[[rc::field("tail @ list_t")]]
struct node *next;
} *list_t;
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "n : Int", "xs : {List Int}")]]
#else
[[rc::parameters("p : loc", "n : Z", "xs : {list Z}")]]
#endif
[[rc::args("p @ &own<{n :: xs} @ list_t>")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("own p : {n :: xs} @ list_t")]]
int list_head(list_t *p) { return (*p)->value; }
