/* Ownership across a verified call.
 * Contract: A caller reads seven after a verified callee updates its stack object.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
[[rc::parameters("p : loc")]]
[[rc::args("p @ &own<int<i32>>")]]
[[rc::ensures("own p : {7} @ int<i32>")]]
void set_seven(int *p) { *p=7; }
[[rc::returns("{7} @ int<i32>")]]
int ownership_call(void) { int n=0; set_seven(&n); return n; }
