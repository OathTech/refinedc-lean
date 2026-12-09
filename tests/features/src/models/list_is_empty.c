/* Recursive model case distinction.
 * Contract: Returns whether the mathematical list is empty and preserves the original list.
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
[[rc::parameters("p : loc", "xs : {List Int}")]]
#else
[[rc::parameters("p : loc", "xs : {list Z}")]]
#endif
[[rc::args("p @ &own<xs @ list_t>")]]
#ifdef REFINEDC_LEAN
[[rc::returns("{decide (xs = [])} @ builtin_boolean")]]
#else
[[rc::returns("{bool_decide (xs = [])} @ builtin_boolean")]]
#endif
[[rc::ensures("own p : xs @ list_t")]]
_Bool list_is_empty(list_t *p) { return *p == NULL; }
