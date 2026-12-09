/* Partial structure postcondition.
 * Contract: Initializes x while preserving uninitialized storage for y.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
struct pair { int x; int y; };
[[rc::parameters("p : loc")]]
[[rc::args("p @ &own<uninit<struct_pair>>")]]
[[rc::ensures("own p : struct<struct_pair, {7} @ int<i32>, uninit<i32>>")]]
void partial_struct(struct pair *p) { p->x=7; }
