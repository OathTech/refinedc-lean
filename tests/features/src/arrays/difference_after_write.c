/* difference after write.
 * Contract: Returns 1 without relying on local array initializer support.
 * Reference: pinned RefinedC tutorial/t07_arrays.c.
 */
[[rc::returns("{1} @ int<i32>")]]
int difference_after_write(void) { int a[2]; return (a+1)-a; }
