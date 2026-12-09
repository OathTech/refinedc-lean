/* Byte-region split by pointer arithmetic.
 * Contract: Returns the suffix pointer and separate ownership of the first four bytes.
 * Reference: pinned RefinedC theories/typing/bytes.v.
 */
[[rc::parameters("p : loc")]]
[[rc::args("p @ &own<uninit<{ly_with_align 8 1}>>")]]
[[rc::returns("{p +ₗ 4} @ &own<uninit<{ly_with_align 4 1}>>")]]
[[rc::ensures("own p : uninit<{ly_with_align 4 1}>")]]
unsigned char *byte_split(unsigned char *p) { return p+4; }
