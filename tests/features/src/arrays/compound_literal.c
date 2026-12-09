/* compound literal.
 * Contract: Returns exactly 4; pointer differences stay within one array.
 * Reference: pinned RefinedC tutorial/t07_arrays.c.
 */
[[rc::returns("{4} @ int<i32>")]]
int compound_literal(void) { int *p=(int[]){3,4}; return p[1]; }
