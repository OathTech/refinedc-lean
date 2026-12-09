/* string.
 * Contract: Returns exactly 98 from the named C storage/type form.
 * Reference: pinned RefinedC tutorial/t05_main.c.
 */
[[rc::returns("{98} @ int<i32>")]]
int string(void) { const char *s="ab"; return s[1]; }
