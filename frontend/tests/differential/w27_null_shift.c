/* a pure array shift of a null pointer: since cerberus-lean 03c8b4451 (upstream f4a3a3d54) the driver answers
   UB046_array_pointer_outside where the previous pin crashed (UPSTREAM-CRASH/CerbMem.arrayShiftNull); the stepper is stuck
   at the at_offset of NULL — an agreement of the stuck kind */
int main(void) { int *p = 0; return &p[1] == 0; }
