/* Global write.
 * Contract: Uses an explicit global ownership contract; global initialization is a separate assumption.
 * Reference: pinned RefinedC tutorial/t05_main.c.
 */
[[rc::global("int<i32>")]]
int counter=3;
[[rc::requires("global counter : {3} @ int<i32>")]]
[[rc::returns("{7} @ int<i32>")]]
[[rc::ensures("global counter : {7} @ int<i32>")]]
int write(void) { counter=7; return counter; }
