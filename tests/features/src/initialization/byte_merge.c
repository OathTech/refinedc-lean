/* Adjacent byte-region reassembly.
 * Contract: Combines adjacent four-byte owned regions into the original eight-byte region.
 * Reference: pinned RefinedC theories/typing/bytes.v.
 */
[[rc::parameters("p : loc")]]
[[rc::args("p @ &own<uninit<{ly_with_align 4 1}>>", "{p +ₗ 4} @ &own<uninit<{ly_with_align 4 1}>>")]]
[[rc::returns("p @ &own<uninit<{ly_with_align 8 1}>>")]]
unsigned char *byte_merge(unsigned char *p, unsigned char *q) { return p; }
