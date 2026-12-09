/* partial initialization.
 * Contract: Returns exactly 7 after the indicated aggregate operation.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
struct pair { int x; int y; };
[[rc::returns("{7} @ int<i32>")]]
int partial_initialization(void) { struct pair p; p.x=3; p.y=4; return p.x+p.y; }
