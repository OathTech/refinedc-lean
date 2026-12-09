/* static local.
 * Contract: Returns exactly 7 from the named C storage/type form.
 * Reference: pinned RefinedC tutorial/t05_main.c.
 */
[[rc::returns("{7} @ int<i32>")]]
int static_local(void) { static int n=7; return n; }
