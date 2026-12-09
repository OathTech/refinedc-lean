/* Forward declaration and body.
 * Contract: Uses the contract of a function defined after the caller.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
[[rc::returns("{7} @ int<i32>")]]
int later(void);
[[rc::returns("{7} @ int<i32>")]]
int forward_declaration(void) { return later(); }
int later(void) { return 7; }
