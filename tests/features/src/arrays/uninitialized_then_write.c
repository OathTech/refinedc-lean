/* uninitialized then write.
 * Contract: Returns 4 without relying on local array initializer support.
 * Reference: pinned RefinedC tutorial/t07_arrays.c.
 */
[[rc::returns("{4} @ int<i32>")]]
int uninitialized_then_write(void) { int a[2]; a[0]=3; a[1]=4; return a[1]; }
