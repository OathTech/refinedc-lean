/* Empty recursive list model.
 * Contract: Returns a null list with the empty mathematical contents.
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
[[rc::returns("{[]} @ list_t")]]
list_t list_empty(void) { return NULL; }
