/* omitted initializer.
 * Contract: Returns exactly 0 after the indicated aggregate operation.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
struct pair { int x; int y; };
[[rc::returns("{0} @ int<i32>")]]
int omitted_initializer(void) { struct pair p = {.x = 3}; return p.y; }
