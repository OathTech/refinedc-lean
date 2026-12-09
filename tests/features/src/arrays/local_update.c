/* local update.
 * Contract: Returns exactly 11; pointer differences stay within one array.
 * Reference: pinned RefinedC tutorial/t07_arrays.c.
 */
[[rc::returns("{11} @ int<i32>")]]
int local_update(void) { int a[2]={3,4}; a[0]=7; return a[0]+a[1]; }
