/* return by value.
 * Contract: Preserves exact field refinements across the aggregate calling convention.
 * Reference: pinned RefinedC tutorial/t06_struct.c.
 */
struct pair { int x; int y; };
[[rc::args("{3} @ int<i32>")]]
[[rc::returns("struct<struct_pair, {3} @ int<i32>, {4} @ int<i32>>")]]
struct pair return_by_value(int n) { return (struct pair){n,4}; }
