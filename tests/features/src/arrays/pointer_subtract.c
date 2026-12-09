/* pointer subtract.
 * Contract: Returns exactly 1; pointer differences stay within one array.
 * Reference: pinned RefinedC tutorial/t07_arrays.c.
 */
[[rc::returns("{1} @ int<i32>")]]
int pointer_subtract(void) { int a[2]={3,4}; return (a+1)-a; }
