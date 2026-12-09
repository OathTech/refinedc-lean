/* zero initialize.
 * Contract: Returns exactly 0; pointer differences stay within one array.
 * Reference: pinned RefinedC tutorial/t07_arrays.c.
 */
[[rc::returns("{0} @ int<i32>")]]
int zero_initialize(void) { int a[2]={3}; return a[1]; }
