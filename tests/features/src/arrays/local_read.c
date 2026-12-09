/* local read.
 * Contract: Returns exactly 4; pointer differences stay within one array.
 * Reference: pinned RefinedC tutorial/t07_arrays.c.
 */
[[rc::returns("{4} @ int<i32>")]]
int local_read(void) { int a[2]={3,4}; return a[1]; }
