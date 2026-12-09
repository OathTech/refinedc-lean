// NORMALISATION.md D2 (the call through a function pointer, its argument arm): a null pointer constant spelled as an
// integer passed to a pointer parameter through a function pointer. RefinedC's frontend supplies a goal type for the
// pointer parameter nowhere (ail_to_coq.ml:881-882); the port, under the ratified policy, writes the explicit cast's
// `UnOp (CastOp $ PtrOp) (IntOp i32) (i2v 0 i32)` as C11 6.5.2.2 paragraph 7 requires.
#define NULL 0
struct node { int value; struct node *next; };
int is_end(struct node *p) { return 1; }
int probe(int (*check)(struct node *)) { return check(NULL); }
