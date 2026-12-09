/* Negative control. The packed struct occupies five bytes on the target ABI. */
struct [[gnu::packed]] packed_pair {
    char c;
    int i;
};

[[rc::returns("{8} @ int<i32>")]]
int packed_layout(void) {
    return (int)sizeof(struct packed_pair);
}
