/* typedef.
 * Contract: Returns exactly 7 from the named C storage/type form.
 * Reference: pinned RefinedC tutorial/t05_main.c.
 */
typedef unsigned int count_t;
[[rc::returns("{7} @ int<i32>")]]
int typedef_case(void) { count_t n=7; return n; }
