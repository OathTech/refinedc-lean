/* Negative control. The nine-byte array is the largest member. The four-aligned union occupies 12 bytes. */
union U { char bytes[9]; int i; };

[[rc::returns("{9} @ int<i32>")]]
int union_tail_padding(void) {
    return (int)sizeof(union U);
}
