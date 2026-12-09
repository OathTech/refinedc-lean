/* Negative control. The aligned flexible member raises the structure alignment and size to eight. */
struct F { char c; _Alignas(8) char tail[]; };

[[rc::returns("{1} @ int<i32>")]]
int flexible_member_alignment(void) {
    return (int)sizeof(struct F);
}
