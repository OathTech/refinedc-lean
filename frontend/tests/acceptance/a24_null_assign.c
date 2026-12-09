// NORMALISATION.md D2 (the assignment arm): a null pointer constant spelled as an integer assigned to a pointer.
// RefinedC's frontend supplies a goal type for a pointer assignment nowhere (ail_to_coq.ml:1126-1131), so the stored
// value is the four-byte integer where C11 6.5.16.1 requires the conversion to the pointer type; the port, under the
// ratified policy, writes the explicit cast's `UnOp (CastOp $ PtrOp) (IntOp i32) (i2v 0 i32)` as the stored value.
#define NULL 0
struct node { int value; struct node *next; };
void clear(struct node *p) { p->next = NULL; }
