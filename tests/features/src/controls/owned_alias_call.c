/* Exclusive aliasing rejection.
 * Contract: Passes the same local twice to a contract requiring two exclusive locations; rejection is required.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
[[rc::parameters("p : loc", "q : loc")]]
[[rc::args("p @ &own<int<i32>>", "q @ &own<int<i32>>")]]
[[rc::ensures("own p : int<i32>", "own q : int<i32>")]]
void two(int *p,int *q);
[[rc::ensures("True")]]
void owned_alias_call(void) { int n=0; two(&n,&n); }
