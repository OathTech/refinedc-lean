// NORMALISATION.md D2 (the direct call's argument arm): a null pointer constant spelled as an integer passed to a
// pointer parameter. RefinedC's frontend supplies a goal type for a pointer parameter nowhere (ail_to_coq.ml:757-758),
// so the argument is the four-byte integer where C11 6.5.2.2 paragraph 7 requires the conversion to the parameter's type;
// the port, under the ratified policy, writes the explicit cast's `UnOp (CastOp $ PtrOp) (IntOp i32) (i2v 0 i32)`.
#define NULL 0
struct node { int value; struct node *next; };
int is_end(struct node *p) { return 1; }
int probe(void) { return is_end(NULL); }
