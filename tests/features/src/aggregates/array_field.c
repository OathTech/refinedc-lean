/* Array field in a structure.
 * Contract: Writes one array element and preserves its neighbor.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
struct box { int a[2]; };
[[rc::returns("{4} @ int<i32>")]]
int array_field(void) { struct box p = {{3,4}}; p.a[0]=7; return p.a[1]; }
