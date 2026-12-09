/* update.
 * Contract: Returns exactly 11 after the indicated aggregate operation.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
struct pair { int x; int y; };
[[rc::returns("{11} @ int<i32>")]]
int update(void) { struct pair p = {3, 4}; p.x = 7; return p.x + p.y; }
