/* compound address.
 * Contract: Returns exactly 4 after the indicated aggregate operation.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
struct pair { int x; int y; };
[[rc::returns("{4} @ int<i32>")]]
int compound_address(void) { struct pair *p = &(struct pair){.x=3,.y=4}; return p->y; }
