// NORMALISATION.md D2 (the return arm): a null pointer constant spelled as an integer returned from a pointer-returning
// function. RefinedC's frontend supplies a goal type for a pointer return nowhere (ail_to_coq.ml:1086-1095), so it
// writes `Return (i2v 0 i32)` -- a four-byte integer where C11 6.8.6.4 requires the conversion to the pointer type; the
// port, under the ratified policy, writes the explicit cast's `UnOp (CastOp $ PtrOp) (IntOp i32) (i2v 0 i32)`, which
// Caesium's CastOpIP evaluates to NULL_loc. The verdict pins upstream's differing lines in a23_null_return.policy.diff.
// Copied from the simulation worker's reproducer scripts/probes/shared-null-zero-return.c (w4-shared-heap-simulation at
// 61a2f223), its own header kept below.
/* Open upstream-lowering obstruction: this must eventually be admitted.
   Caesium currently returns integer zero; Core returns a null pointer. */
#define NULL 0
struct node { int value; struct node *next; unsigned char *data; };
struct node *clear(struct node *p) { return NULL; }
