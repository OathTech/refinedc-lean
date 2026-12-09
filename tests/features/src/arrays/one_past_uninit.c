/* one past uninit.
 * Contract: Returns 2 without relying on local array initializer support.
 * Reference: pinned RefinedC tutorial/t07_arrays.c.
 */
[[rc::returns("{2} @ int<i32>")]]
int one_past_uninit(void) { int a[2]; return (a+2)-a; }
