/* copy.
 * Contract: Returns exactly 7 after the indicated aggregate operation.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
struct pair { int x; int y; };
[[rc::returns("{7} @ int<i32>")]]
int copy(void) { struct pair p = {3, 4}; struct pair q = p; q.x = 7; return p.x + q.y; }
