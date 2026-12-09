/* size_t against int: the Ail type checker's common type is size_t (ailTypesAux.lem's NON-STD size_t case), while the
   Core translation's usual arithmetic conversion has no size_t case and narrows both operands through
   `if all_values_representable_in(size_t, int) then conv_int(int, .) else conv_int(unsigned int, .)`
   (translation.lem:1468-1475): the driver compares 2^32 with 0 at 32 bits (true), Caesium at size_t (false) —
   a driver defect, declared; the swapped `!=` form is w25 */
#include <stddef.h>
int main(void) { size_t x = (size_t)1 << 32; return x == 0; }
