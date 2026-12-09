/* The arithmetic right shift of a negative operand (BSD-3-Clause, project LICENSE).
 * The specification includes every signed 32-bit value, with a valid count.
 * The typing rule is the extension RefinedC.LeanSupport.ArithShift, on in the
 * default mode; a compat project is as upstream RefinedC and needs 0 <= x.
 */

[[rc::parameters("x : Int", "k : Int")]]
[[rc::args("x @ int<i32>", "k @ int<i32>")]]
[[rc::requires("{0 ≤ k}", "{k < 32}")]]
[[rc::returns("{x ≫ k} @ int<i32>")]]
int sar(int x, int k) { return x >> k; }
