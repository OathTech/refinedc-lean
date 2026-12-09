/* enum.
 * Contract: Returns exactly 4 from the named C storage/type form.
 * Reference: pinned RefinedC tutorial/t05_main.c.
 */
enum color { red=3, blue=4 };
[[rc::returns("{4} @ int<i32>")]]
int enum_case(void) { return blue; }
