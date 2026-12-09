/* the second form of w24's point: the int operand first and `!=` (translation.lem's `(_, Size_t)` side and the
   `Ne` arm of translate_equality_operator): the driver's narrowed comparison answers `0 != 2^32` false, Caesium's
   size_t comparison true — the same declared driver defect */
#include <stddef.h>
int main(void) { size_t x = (size_t)1 << 32; return 0 != x; }
