/* Recursive model across callback contract.
 * Contract: The caller returns the reversed logical contents promised by its callback; callback implementation is a premise.
 * Reference: pinned RefinedC examples/tests.c.
 */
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
#ifdef REFINEDC_LEAN
[[rc::parameters("xs : {List Int}")]]
[[rc::args("function_ptr<{fn(∀ ys : List Int; ys @@ list_t; True) → ∃ () : Unit, ys.reverse @@ list_t; True}>", "xs @ list_t")]]
[[rc::returns("{xs.reverse} @ list_t")]]
#else
[[rc::parameters("xs : {list Z}")]]
[[rc::args("function_ptr<{fn(∀ ys : list Z; ys @ list_t; True) → ∃ () : (), (reverse ys) @ list_t; True}>", "xs @ list_t")]]
[[rc::returns("{reverse xs} @ list_t")]]
#endif
list_t model_callback(list_t (*f)(list_t),list_t p) { return f(p); }
