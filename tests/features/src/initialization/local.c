/* Local initialization.
 * Contract: Reads seven after initializing a previously uninitialized local.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
[[rc::returns("{7} @ int<i32>")]]
int local(void) { int n; n = 7; return n; }
