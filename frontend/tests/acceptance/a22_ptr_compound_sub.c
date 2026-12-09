// NORMALISATION.md D1: compound assignment with a pointer left operand. RefinedC's frontend crashes on `-=` (its Sub
// arm tests the right operand and calls usual_arithmetic on the pointer); the port, under the ratified policy, types it
// as C17 6.5.16.2 does and accepts. `+=` is accepted by both (the Add arm tests the left operand).
typedef unsigned char xmlChar;
struct in { const xmlChar *cur; unsigned long consumed; };
void shrink(struct in *p, unsigned long ret) { p->cur -= ret; p->consumed += ret; }
void grow(struct in *p, int n) { p->cur += n; }
