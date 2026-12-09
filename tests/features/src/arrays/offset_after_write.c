/* offset after write.
 * Contract: Returns 4 without relying on local array initializer support.
 * Reference: pinned RefinedC tutorial/t07_arrays.c.
 */
[[rc::returns("{4} @ int<i32>")]]
int offset_after_write(void) { int a[2]; a[0]=3; a[1]=4; int *p=a+1; return *p; }
