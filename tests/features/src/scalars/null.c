/* Null pointer refinement.
 * Contract: Returns the null pointer.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
[[rc::returns("null")]]
void *null(void) { return (void *)0; }
