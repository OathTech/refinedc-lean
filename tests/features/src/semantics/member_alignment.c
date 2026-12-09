/* Negative control. The aligned int starts at byte eight on the target ABI. */
struct aligned_member {
    char c;
    _Alignas(8) int i;
};

[[rc::returns("{8} @ int<i32>")]]
int member_alignment(void) {
    return (int)sizeof(struct aligned_member);
}
