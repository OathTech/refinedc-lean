/* a right shift of a negative value: implementation-defined in C, arithmetic in Cerberus's implementation;
   policy B1 aligns Caesium's formerly stuck negative-left shift (the suite's minimal/099-negative-right-shift.c) */
int main(void) { int x = -8; return -(x >> 1); }
