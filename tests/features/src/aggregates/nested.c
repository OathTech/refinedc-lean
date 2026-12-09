/* Nested structure fields.
 * Contract: Returns the inner field value four.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
struct pair { int x; int y; };
struct outer { struct pair inner; };
[[rc::returns("{4} @ int<i32>")]]
int nested(void) { struct outer p = {{3,4}}; return p.inner.y; }
