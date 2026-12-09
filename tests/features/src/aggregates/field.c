/* field.
 * Contract: Returns exactly 4 after the indicated aggregate operation.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
struct pair { int x; int y; };
[[rc::returns("{4} @ int<i32>")]]
int field(void) { struct pair p = {3, 4}; return p.y; }
