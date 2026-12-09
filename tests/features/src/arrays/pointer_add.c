/* pointer add.
 * Contract: Returns exactly 4; pointer differences stay within one array.
 * Reference: pinned RefinedC tutorial/t07_arrays.c.
 */
[[rc::returns("{4} @ int<i32>")]]
int pointer_add(void) { int a[2]={3,4}; int *p=a+1; return *p; }
