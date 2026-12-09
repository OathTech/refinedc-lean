/* Recursive model update and folding.
 * Contract: Replaces the head by seven, preserving the tail and original root location.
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
[[rc::ensures("own p : {7 :: xs} @ list_t")]]
void list_update(list_t *p) { (*p)->value=7; }
