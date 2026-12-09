/* Symbolic shift operand with constant count.
 * Contract: The left shift doubles a bounded nonnegative input.
 * Reference: pinned RefinedC examples/shift.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Nat")]]
#else
[[rc::parameters("n : nat")]]
#endif
[[rc::args("n @ int<u32>")]]
[[rc::requires("{2 * n ≤ max_int u32}")]]
[[rc::returns("{2 * n} @ int<u32>")]]
unsigned int symbolic_shift(unsigned int n) { return n << 1; }
