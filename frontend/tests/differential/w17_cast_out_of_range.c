/* an integer cast outside the target type's range: C (and Cerberus) wraps to 0xBC; Caesium's CastOpII needs the
   value in range (val_of_Z) and is stuck (minimal/047-cast.c of the suite shows the same) */
int main(void) { int x = 0xABC; return (char)x & 0xFF; }
