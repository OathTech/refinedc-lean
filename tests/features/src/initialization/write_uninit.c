/* Initialize caller-owned storage.
 * Contract: Returns the same location initialized to one.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
[[rc::parameters("p : loc")]]
[[rc::args("p @ &own<uninit<i32>>")]]
[[rc::ensures("own p : {1} @ int<i32>")]]
void write_uninit(int *p) { *p = 1; }
