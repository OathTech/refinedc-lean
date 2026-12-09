/* Array-field write and preservation.
 * Contract: Initializes both entries then updates one; observes both as 74.
 * Reference: pinned RefinedC tutorial/t07_arrays.c.
 */
struct pair { int a[2]; };
[[rc::returns("{74} @ int<i32>")]]
int array_field_writes(void) { struct pair p; p.a[0]=3; p.a[1]=4; p.a[0]=7; return p.a[0]*10+p.a[1]; }
