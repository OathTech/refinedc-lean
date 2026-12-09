/* pass by value.
 * Contract: Preserves exact field refinements across the aggregate calling convention.
 * Reference: pinned RefinedC tutorial/t06_struct.c.
 */
struct pair { int x; int y; };
[[rc::args("struct<struct_pair, {3} @ int<i32>, {4} @ int<i32>>")]]
[[rc::returns("{4} @ int<i32>")]]
int pass_by_value(struct pair p) { return p.y; }
