/* Global read.
 * Contract: Uses an explicit global ownership contract; global initialization is a separate assumption.
 * Reference: pinned RefinedC tutorial/t05_main.c.
 */
[[rc::global("int<i32>")]]
int counter=3;
[[rc::requires("global counter : {3} @ int<i32>")]]
[[rc::returns("{3} @ int<i32>")]]
[[rc::ensures("global counter : {3} @ int<i32>")]]
int read(void) { return counter; }
