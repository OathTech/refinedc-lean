/* one past.
 * Contract: Returns exactly 2; pointer differences stay within one array.
 * Reference: pinned RefinedC tutorial/t07_arrays.c.
 */
[[rc::returns("{2} @ int<i32>")]]
int one_past(void) { int a[2]={3,4}; int *p=a+2; return p-a; }
